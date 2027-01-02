#include "cartvm.h"

#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CART_MAGIC_0 'C'
#define CART_MAGIC_1 'A'
#define CART_MAGIC_2 'R'
#define CART_MAGIC_3 'T'
#define CART_FORMAT_V1 1u
#define CART_HEADER_BYTES 64u
#define CART_SECTION_BYTES 16u
#define CART_MAX_SECTIONS 8u
#define CART_MANIFEST_MAX 4096u
#define CART_ISA_RVC 1u

#define CART_RO_BASE 0x10000000u
#define CART_RW_BASE 0x20000000u
#define CART_SEGMENT_MAX 0x10000000u
#define CART_EVENT_BYTES 96u

#define SECTION_MANIFEST 1u
#define SECTION_RO 2u
#define SECTION_DATA 3u
#define SECTION_ICON 4u
#define SECTION_SIGNATURE 5u

#define TAG_ID 1u
#define TAG_NAME 2u
#define TAG_VERSION 3u
#define TAG_ABI 4u

#define PILOT_STATE_MAGIC 0x56434831u /* "VCH1" */

typedef struct {
    uint16_t type;
    uint16_t source_svc_id;
    uint32_t target_app_gen;
    uint32_t coalesce_key;
    uint32_t arg0;
    int32_t  arg1;
    uint32_t handle;
    uint16_t payload_len;
    uint16_t flags;
    uint8_t  payload[64];
} pilot_cart_event_t;

_Static_assert(sizeof(pilot_cart_event_t) == 92u, "cart_event_t must be 92 bytes");

typedef struct {
    uint32_t kind;
    uint32_t reason;
    uint32_t touched_keys;
} pilot_obs_event_t;

typedef struct {
    uint32_t          magic;
    uint32_t          scenario;
    uint32_t          status;
    uint32_t          result_code;
    uint32_t          result_val_lo;
    uint32_t          result_val_hi;
    uint32_t          observer_count;
    pilot_obs_event_t observer_events[4];
    uint32_t          acc1_lo;
    uint32_t          acc2_lo;
    uint32_t          acc3_lo;
    uint32_t          alloc_count;
    uint32_t          dealloc_count;
    uint32_t          used_bytes;
    uint32_t          peak_bytes;
    uint32_t          bump_cursor;
    uint32_t          arena_cap;
    uint32_t          peak_live_bytes;
    uint32_t          oom_count;
    uint32_t          _pad[2];
    uint8_t           arena[65536];
} pilot_state_t;

_Static_assert(offsetof(pilot_state_t, arena) == 128u, "PilotState header must be 128 bytes");

typedef struct {
    uint32_t offset;
    uint32_t length;
    uint32_t crc;
} cart_part_t;

typedef struct {
    uint32_t    isa_flags;
    uint32_t    file_size;
    uint32_t    entry;
    uint32_t    ram_bytes;
    uint32_t    stack_bytes;
    cart_part_t manifest;
    cart_part_t ro;
    cart_part_t data;
    cart_part_t icon;
    char        app_id[32];
    char        app_name[48];
    uint16_t    abi_ver;
} cart_parsed_t;

static uint16_t le16(const uint8_t *p) {
    return (uint16_t)p[0] | ((uint16_t)p[1] << 8);
}

static uint32_t le32(const uint8_t *p) {
    return (uint32_t)le16(p) | ((uint32_t)le16(p + 2) << 16);
}

static uint32_t crc32_update(uint32_t crc, const uint8_t *data, size_t len) {
    static const uint32_t nibble[16] = {
        0x00000000u, 0x1db71064u, 0x3b6e20c8u, 0x26d930acu,
        0x76dc4190u, 0x6b6b51f4u, 0x4db26158u, 0x5005713cu,
        0xedb88320u, 0xf00f9344u, 0xd6d6a3e8u, 0xcb61b38cu,
        0x9b64c2b0u, 0x86d3d2d4u, 0xa00ae278u, 0xbdbdf21cu
    };
    crc = ~crc;
    for (size_t i = 0u; i < len; ++i) {
        crc ^= data[i];
        crc = (crc >> 4) ^ nibble[crc & 15u];
        crc = (crc >> 4) ^ nibble[crc & 15u];
    }
    return ~crc;
}

static bool all_zero(const uint8_t *p, size_t len) {
    for (size_t i = 0u; i < len; ++i) {
        if (p[i] != 0u) return false;
    }
    return true;
}

static bool parse_manifest(const uint8_t *tlv, size_t len, cart_parsed_t *out) {
    size_t at = 0u;
    bool has_id = false, has_name = false, has_abi = false;
    while (at < len) {
        if (len - at < 4u) return false;
        const uint16_t tag = le16(tlv + at);
        const uint16_t n = le16(tlv + at + 2u);
        const size_t room = ((size_t)n + 3u) & ~(size_t)3u;
        const uint8_t *v = tlv + at + 4u;
        if (room > len - at - 4u || !all_zero(v + n, room - n)) return false;
        at += 4u + room;

        if (tag == TAG_ID) {
            if (n == 0u || n >= sizeof(out->app_id)) return false;
            memcpy(out->app_id, v, n);
            out->app_id[n] = '\0';
            has_id = true;
        } else if (tag == TAG_NAME) {
            if (n == 0u || n >= sizeof(out->app_name)) return false;
            memcpy(out->app_name, v, n);
            out->app_name[n] = '\0';
            has_name = true;
        } else if (tag == TAG_ABI) {
            if (n != 2u) return false;
            out->abi_ver = le16(v);
            has_abi = out->abi_ver != 0u;
        }
    }
    return has_id && has_name && has_abi;
}

static bool parse_and_verify_cart(const uint8_t *buf, size_t len, cart_parsed_t *out) {
    memset(out, 0, sizeof(*out));
    if (len < CART_HEADER_BYTES) {
        fprintf(stderr, "error: .cart too small (%zu bytes)\n", len);
        return false;
    }
    if (buf[0] != CART_MAGIC_0 || buf[1] != CART_MAGIC_1 ||
        buf[2] != CART_MAGIC_2 || buf[3] != CART_MAGIC_3) {
        fprintf(stderr, "error: invalid .cart magic\n");
        return false;
    }
    if (le16(buf + 4) != CART_FORMAT_V1 || le16(buf + 6) != CART_HEADER_BYTES) {
        fprintf(stderr, "error: unsupported .cart format/header size\n");
        return false;
    }
    const uint32_t count = le16(buf + 28);
    const uint32_t head_bytes = CART_HEADER_BYTES + count * CART_SECTION_BYTES;
    if (count < 2u || count > CART_MAX_SECTIONS || len < head_bytes) {
        fprintf(stderr, "error: invalid section count %u\n", count);
        return false;
    }
    if (!all_zero(buf + 30, 2u) || !all_zero(buf + 48, 12u)) {
        fprintf(stderr, "error: non-zero reserved header bytes\n");
        return false;
    }

    uint32_t hcrc = crc32_update(0u, buf, CART_HEADER_BYTES - 4u);
    hcrc = crc32_update(hcrc, buf + CART_HEADER_BYTES, head_bytes - CART_HEADER_BYTES);
    if (hcrc != le32(buf + 60)) {
        fprintf(stderr, "error: header CRC32 mismatch (got %#010x, expected %#010x)\n",
                hcrc, le32(buf + 60));
        return false;
    }

    out->isa_flags = le32(buf + 8);
    out->file_size = le32(buf + 12);
    out->entry = le32(buf + 16);
    out->ram_bytes = le32(buf + 20);
    out->stack_bytes = le32(buf + 24);
    if (out->file_size != len) {
        fprintf(stderr, "error: file size mismatch (%zu vs header %u)\n", len, out->file_size);
        return false;
    }
    const uint32_t supported_isa = CVM_ENABLE_RVC ? CART_ISA_RVC : 0u;
    if ((out->isa_flags & ~supported_isa) != 0u) {
        fprintf(stderr, "error: unsupported isa_flags %#x\n", out->isa_flags);
        return false;
    }

    uint32_t end = head_bytes;
    uint32_t last_type = 0u;
    for (uint32_t i = 0u; i < count; ++i) {
        const uint8_t *s = buf + CART_HEADER_BYTES + i * CART_SECTION_BYTES;
        const uint16_t stype = le16(s);
        const uint16_t sflags = le16(s + 2);
        const cart_part_t part = { le32(s + 4), le32(s + 8), le32(s + 12) };
        if (stype <= last_type || sflags > 1u || part.offset != ((end + 3u) & ~3u) ||
            part.offset > out->file_size || part.length > out->file_size - part.offset) {
            fprintf(stderr, "error: malformed section %u\n", i);
            return false;
        }
        const uint32_t actual_crc = crc32_update(0u, buf + part.offset, part.length);
        if (actual_crc != part.crc) {
            fprintf(stderr, "error: section %u (type=%u) CRC32 mismatch (%#010x vs %#010x)\n",
                    i, stype, actual_crc, part.crc);
            return false;
        }
        end = part.offset + part.length;
        last_type = stype;
        if (stype == SECTION_MANIFEST) out->manifest = part;
        else if (stype == SECTION_RO) out->ro = part;
        else if (stype == SECTION_DATA) out->data = part;
        else if (stype == SECTION_ICON) out->icon = part;
        else if (stype > SECTION_SIGNATURE && sflags != 0u) {
            fprintf(stderr, "error: unknown required section type %u\n", stype);
            return false;
        }
    }
    if (end != out->file_size) {
        fprintf(stderr, "error: trailing bytes after sections\n");
        return false;
    }
    const uint32_t align = (out->isa_flags & CART_ISA_RVC) ? 2u : 4u;
    if (out->manifest.length == 0u || out->manifest.length > CART_MANIFEST_MAX ||
        out->ro.length == 0u || out->ro.length > CART_SEGMENT_MAX ||
        out->entry % align != 0u || out->entry < CART_RO_BASE ||
        out->entry - CART_RO_BASE >= out->ro.length ||
        out->ram_bytes > CART_SEGMENT_MAX || out->stack_bytes == 0u ||
        (out->stack_bytes % 16u) != 0u || out->stack_bytes > out->ram_bytes ||
        out->ram_bytes - out->stack_bytes < CART_EVENT_BYTES ||
        out->ram_bytes - out->stack_bytes - CART_EVENT_BYTES < out->data.length) {
        fprintf(stderr, "error: invalid image geometry\n");
        return false;
    }
    if (!parse_manifest(buf + out->manifest.offset, out->manifest.length, out)) {
        fprintf(stderr, "error: invalid manifest TLV\n");
        return false;
    }
    return true;
}

static void init_vm(cvm_t *vm, uint8_t *rw, const uint8_t *cart_bytes, const cart_parsed_t *cart) {
    memset(vm, 0, sizeof(*vm));
    memset(rw, 0, cart->ram_bytes);
    if (cart->data.length != 0u) {
        memcpy(rw + cart->stack_bytes + CART_EVENT_BYTES, cart_bytes + cart->data.offset,
               cart->data.length);
    }
    vm->ro = cart_bytes + cart->ro.offset;
    vm->ro_base = CART_RO_BASE;
    vm->ro_size = cart->ro.length;
    vm->rw = rw;
    vm->rw_base = CART_RW_BASE;
    vm->rw_size = cart->ram_bytes;
}

static void prepare_event(cvm_t *vm, const cart_parsed_t *cart, uint32_t scenario) {
    pilot_cart_event_t ev;
    memset(&ev, 0, sizeof(ev));
    ev.type = 1u; /* CART_EV_APP_START */
    ev.arg0 = scenario;

    memset(vm->x, 0, sizeof(vm->x));
    vm->x[2] = CART_RW_BASE + cart->stack_bytes; /* sp */
    memcpy(vm->rw + cart->stack_bytes, &ev, sizeof(ev));
    vm->x[10] = CART_RW_BASE + cart->stack_bytes; /* a0 = &event */
    vm->pc = cart->entry;
    vm->fault = CVM_FAULT_NONE;
    vm->fault_addr = 0u;
}

static bool run_event_sliced(cvm_t *vm, uint32_t slice_insns, uint32_t max_total_insns,
                             uint32_t *out_insns, uint32_t *out_slices) {
    uint32_t total = 0u;
    uint32_t slices = 0u;
    for (;;) {
        uint32_t used = 0u;
        const cvm_stop_t stop = cvm_run(vm, slice_insns, &used);
        total += used;
        slices += 1u;
        if (stop == CVM_ECALL) {
            if (vm->x[17] != 0u) {
                fprintf(stderr, "error: unexpected ecall a7=%u\n", vm->x[17]);
                return false;
            }
            if (vm->x[10] != 0u) {
                fprintf(stderr, "error: guest returned non-zero status a0=%u\n", vm->x[10]);
                return false;
            }
            *out_insns = total;
            *out_slices = slices;
            return true;
        }
        if (stop == CVM_FAULT) {
            fprintf(stderr, "error: VM fault=%d at pc=%#010x addr=%#010x after %u insns\n",
                    (int)vm->fault, vm->pc, vm->fault_addr, total);
            return false;
        }
        if (total >= max_total_insns) {
            fprintf(stderr, "error: exceeded max_total_insns=%u\n", max_total_insns);
            return false;
        }
    }
}

static const pilot_state_t *find_pilot_state(const uint8_t *rw, const cart_parsed_t *cart) {
    const uint32_t base_off = cart->stack_bytes + CART_EVENT_BYTES;
    if (base_off + sizeof(pilot_state_t) <= cart->ram_bytes) {
        const pilot_state_t *st = (const pilot_state_t *)(rw + base_off);
        if (st->magic == PILOT_STATE_MAGIC) {
            return st;
        }
    }
    for (uint32_t off = (base_off + 15u) & ~15u;
         off + sizeof(pilot_state_t) <= cart->ram_bytes;
         off += 16u) {
        const pilot_state_t *st = (const pilot_state_t *)(rw + off);
        if (st->magic == PILOT_STATE_MAGIC) {
            return st;
        }
    }
    return NULL;
}

static const char *obs_kind_name(uint32_t k) {
    switch (k) {
    case 1u: return "CandidateAccepted";
    case 2u: return "CandidateFailed";
    case 3u: return "FallbackSucceeded";
    case 4u: return "FallbackFailed";
    default: return "Unknown";
    }
}

static const char *obs_reason_name(uint32_t r) {
    switch (r) {
    case 0u: return "None";
    case 1u: return "AdapterOkFailed";
    case 2u: return "WitnessRejected";
    default: return "Unknown";
    }
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: %s <path-to-vouch_pilot.cart>\n", argv[0]);
        return 2;
    }

    FILE *fp = fopen(argv[1], "rb");
    if (!fp) {
        perror("fopen");
        return 1;
    }
    if (fseek(fp, 0, SEEK_END) != 0) {
        perror("fseek");
        fclose(fp);
        return 1;
    }
    const long fsize_long = ftell(fp);
    if (fsize_long <= 0 || fseek(fp, 0, SEEK_SET) != 0) {
        fprintf(stderr, "error: invalid file size\n");
        fclose(fp);
        return 1;
    }
    const size_t fsize = (size_t)fsize_long;
    uint8_t *cart_bytes = (uint8_t *)malloc(fsize);
    if (!cart_bytes) {
        fprintf(stderr, "error: oom reading cart\n");
        fclose(fp);
        return 1;
    }
    if (fread(cart_bytes, 1u, fsize, fp) != fsize) {
        fprintf(stderr, "error: short read\n");
        free(cart_bytes);
        fclose(fp);
        return 1;
    }
    fclose(fp);

    cart_parsed_t cart;
    if (!parse_and_verify_cart(cart_bytes, fsize, &cart)) {
        free(cart_bytes);
        return 1;
    }

    printf("cart_info id=%s name=\"%s\" abi=%u isa_flags=%u entry=%#010x "
           "cart_bytes=%u ro_bytes=%u data_bytes=%u ram_bytes=%u stack_bytes=%u\n",
           cart.app_id, cart.app_name, (unsigned)cart.abi_ver, cart.isa_flags,
           cart.entry, cart.file_size, cart.ro.length, cart.data.length,
           cart.ram_bytes, cart.stack_bytes);

    if (strcmp(cart.app_id, "vouch_pilot") != 0) {
        fprintf(stderr, "error: unexpected app id %s\n", cart.app_id);
        free(cart_bytes);
        return 1;
    }

    uint8_t *rw = (uint8_t *)malloc(cart.ram_bytes);
    if (!rw) {
        fprintf(stderr, "error: oom allocating guest RAM\n");
        free(cart_bytes);
        return 1;
    }

    cvm_t vm;
    init_vm(&vm, rw, cart_bytes, &cart);

    for (uint32_t scenario = 1u; scenario <= 4u; ++scenario) {
        uint32_t insns = 0u, slices = 0u;
        prepare_event(&vm, &cart, scenario);
        if (!run_event_sliced(&vm, 10000000u, 10000000u, &insns, &slices)) {
            free(rw);
            free(cart_bytes);
            return 1;
        }
        const pilot_state_t *st = find_pilot_state(rw, &cart);
        if (!st) {
            fprintf(stderr, "error: PilotState magic not found after scenario %u\n", scenario);
            free(rw);
            free(cart_bytes);
            return 1;
        }
        const uint64_t val = (uint64_t)st->result_val_lo | ((uint64_t)st->result_val_hi << 32);
        printf("scenario=%u insns=%u allocs=%u deallocs=%u live_bytes=%u peak_arena_bytes=%u "
               "peak_live_bytes=%u oom=%u result_code=%u result_val=%" PRIu64
               " acc1=%u acc2=%u acc3=%u obs_count=%u\n",
               scenario, insns, st->alloc_count, st->dealloc_count, st->used_bytes,
               st->peak_bytes, st->peak_live_bytes, st->oom_count, st->result_code,
               val, st->acc1_lo, st->acc2_lo, st->acc3_lo, st->observer_count);
        for (uint32_t j = 0u; j < st->observer_count && j < 4u; ++j) {
            printf("  obs[%u] kind=%s reason=%s touched_keys=%u\n",
                   j,
                   obs_kind_name(st->observer_events[j].kind),
                   obs_reason_name(st->observer_events[j].reason),
                   st->observer_events[j].touched_keys);
        }

        if (st->status != 0u || st->oom_count != 0u || st->used_bytes != 0u) {
            fprintf(stderr, "error: scenario %u invariant failed (status=%u oom=%u live=%u)\n",
                    scenario, st->status, st->oom_count, st->used_bytes);
            free(rw);
            free(cart_bytes);
            return 1;
        }

        if (scenario == 1u) {
            if (st->result_code != 0u || val != 2048u || st->alloc_count != 0u || st->peak_bytes != 0u) {
                fprintf(stderr, "error: scenario 1 assertion failed\n");
                free(rw);
                free(cart_bytes);
                return 1;
            }
        } else if (scenario == 2u) {
            if (st->result_code != 0u || val != 2048u) {
                fprintf(stderr, "error: scenario 2 assertion failed\n");
                free(rw);
                free(cart_bytes);
                return 1;
            }
        } else if (scenario == 3u) {
            if (st->result_code != 1u || st->acc1_lo != 1152u || st->acc2_lo != 512u ||
                st->acc3_lo != 256u || st->observer_count != 1u ||
                st->observer_events[0].kind != 1u || st->observer_events[0].reason != 0u ||
                st->observer_events[0].touched_keys != 1u) {
                fprintf(stderr, "error: scenario 3 assertion failed\n");
                free(rw);
                free(cart_bytes);
                return 1;
            }
        } else if (scenario == 4u) {
            if (st->result_code != 2u || st->acc1_lo != 1024u || st->acc2_lo != 512u ||
                st->acc3_lo != 256u || st->observer_count != 2u ||
                st->observer_events[0].kind != 2u || st->observer_events[0].reason != 1u ||
                st->observer_events[0].touched_keys != 1u ||
                st->observer_events[1].kind != 3u || st->observer_events[1].reason != 0u ||
                st->observer_events[1].touched_keys != 0u) {
                fprintf(stderr, "error: scenario 4 assertion failed\n");
                free(rw);
                free(cart_bytes);
                return 1;
            }
        }
    }

    /* Verify max_insns = 64 instruction-budget slicing determinism on scenario 4. */
    uint8_t *rw_full = (uint8_t *)malloc(cart.ram_bytes);
    uint8_t *rw_sliced = (uint8_t *)malloc(cart.ram_bytes);
    if (!rw_full || !rw_sliced) {
        fprintf(stderr, "error: oom allocating slicing buffers\n");
        free(rw_full);
        free(rw_sliced);
        free(rw);
        free(cart_bytes);
        return 1;
    }

    cvm_t vm_full, vm_sliced;
    init_vm(&vm_full, rw_full, cart_bytes, &cart);
    init_vm(&vm_sliced, rw_sliced, cart_bytes, &cart);
    prepare_event(&vm_full, &cart, 4u);
    prepare_event(&vm_sliced, &cart, 4u);

    uint32_t insns_full = 0u, slices_full = 0u;
    uint32_t insns_sliced = 0u, slices_sliced = 0u;
    if (!run_event_sliced(&vm_full, 10000000u, 10000000u, &insns_full, &slices_full) ||
        !run_event_sliced(&vm_sliced, 64u, 10000000u, &insns_sliced, &slices_sliced)) {
        free(rw_full);
        free(rw_sliced);
        free(rw);
        free(cart_bytes);
        return 1;
    }

    if (insns_full != insns_sliced || slices_full != 1u || slices_sliced < 2u ||
        vm_full.pc != vm_sliced.pc ||
        memcmp(vm_full.x, vm_sliced.x, sizeof(vm_full.x)) != 0 ||
        memcmp(rw_full, rw_sliced, cart.ram_bytes) != 0) {
        fprintf(stderr, "error: slicing determinism mismatch (full=%u/%u sliced=%u/%u)\n",
                insns_full, slices_full, insns_sliced, slices_sliced);
        free(rw_full);
        free(rw_sliced);
        free(rw);
        free(cart_bytes);
        return 1;
    }

    printf("slicing_check scenario=4 slice_budget=64 insns_full=%u insns_sliced=%u slices=%u deterministic=true\n",
           insns_full, insns_sliced, slices_sliced);

    free(rw_full);
    free(rw_sliced);
    free(rw);
    free(cart_bytes);
    return 0;
}
