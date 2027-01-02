use std::collections::BTreeMap;

use num_bigint::BigInt;
use serde::Deserialize;

use vouch_explore::{
    InputDomainSpec, OutputDomainSpec, SamplingProfile, ScalarDomain, SirValue, evaluate_function,
};
use vouch_front::ast::{EnumId, ValType};
use vouch_front::span::{DiagCode, Diagnostic};
use vouch_sir::{SirModule, SirParam};

#[derive(Debug, Deserialize)]
struct TomlDomainFile {
    #[serde(default)]
    inputs: Vec<toml::Table>,
    #[serde(default)]
    input_space: Option<BTreeMap<String, String>>,
    #[serde(default)]
    outputs: Option<toml::Value>,
    #[serde(default)]
    sampling: Option<TomlSamplingSection>,
}

#[derive(Debug, Deserialize)]
struct TomlSamplingSection {
    ledger_keys: Option<Vec<u64>>,
    balance_min: Option<i64>,
    balance_max: Option<i64>,
    tx_amounts: Option<Vec<i64>>,
    list_max_len: Option<usize>,
}

pub struct LoadedDomains {
    pub input: Option<InputDomainSpec>,
    pub output: Option<OutputDomainSpec>,
    pub sampling: Option<SamplingProfile>,
}

pub fn parse_scalar_domain(raw: &str, expected_ty: &ValType) -> Result<ScalarDomain, Diagnostic> {
    let s = raw.trim();
    if s.is_empty() {
        return Err(Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            "empty domain specification",
            None,
        ));
    }

    match expected_ty {
        ValType::Bool => match s {
            "bool" | "Bool" | "false..=true" => Ok(ScalarDomain::bool_full()),
            "true..=true" | "true" => Ok(ScalarDomain::bool_single(true)),
            "false..=false" | "false" => Ok(ScalarDomain::bool_single(false)),
            "true..=false" => Err(Diagnostic::new(
                DiagCode::E0002InvalidDomain,
                "invalid Bool range 'true..=false': false < true",
                None,
            )),
            _ => Err(Diagnostic::new(
                DiagCode::E0002InvalidDomain,
                format!(
                    "invalid Bool domain '{s}'; expected 'false..=true', 'bool', 'true', or 'false'"
                ),
                None,
            )),
        },
        ValType::Int => {
            if let Some((lhs, rhs)) = s.split_once("..=") {
                let min = lhs.trim().parse::<BigInt>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid integer lower bound '{}' in '{s}'", lhs.trim()),
                        None,
                    )
                })?;
                let max = rhs.trim().parse::<BigInt>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid integer upper bound '{}' in '{s}'", rhs.trim()),
                        None,
                    )
                })?;
                ScalarDomain::int_range(min, max, s)
                    .map_err(|msg| Diagnostic::new(DiagCode::E0002InvalidDomain, msg, None))
            } else if s.contains("..") {
                Err(Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!("exclusive range '{s}' is not supported; use inclusive 'min..=max'"),
                    None,
                ))
            } else {
                let val = s.parse::<BigInt>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid integer value or range '{s}'"),
                        None,
                    )
                })?;
                ScalarDomain::int_range(val.clone(), val, s)
                    .map_err(|msg| Diagnostic::new(DiagCode::E0002InvalidDomain, msg, None))
            }
        }
        ValType::U64 => {
            if let Some((lhs, rhs)) = s.split_once("..=") {
                let min = lhs.trim().parse::<u64>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid u64 lower bound '{}' in '{s}'", lhs.trim()),
                        None,
                    )
                })?;
                let max = rhs.trim().parse::<u64>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid u64 upper bound '{}' in '{s}'", rhs.trim()),
                        None,
                    )
                })?;
                ScalarDomain::u64_range(min, max, s)
                    .map_err(|msg| Diagnostic::new(DiagCode::E0002InvalidDomain, msg, None))
            } else if s.contains("..") {
                Err(Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!("exclusive range '{s}' is not supported; use inclusive 'min..=max'"),
                    None,
                ))
            } else {
                let val = s.parse::<u64>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid u64 value or range '{s}'"),
                        None,
                    )
                })?;
                ScalarDomain::u64_range(val, val, s)
                    .map_err(|msg| Diagnostic::new(DiagCode::E0002InvalidDomain, msg, None))
            }
        }
        ValType::I64 => {
            if let Some((lhs, rhs)) = s.split_once("..=") {
                let min = lhs.trim().parse::<i64>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid i64 lower bound '{}' in '{s}'", lhs.trim()),
                        None,
                    )
                })?;
                let max = rhs.trim().parse::<i64>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid i64 upper bound '{}' in '{s}'", rhs.trim()),
                        None,
                    )
                })?;
                ScalarDomain::i64_range(min, max, s)
                    .map_err(|msg| Diagnostic::new(DiagCode::E0002InvalidDomain, msg, None))
            } else if s.contains("..") {
                Err(Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!("exclusive range '{s}' is not supported; use inclusive 'min..=max'"),
                    None,
                ))
            } else {
                let val = s.parse::<i64>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid i64 value or range '{s}'"),
                        None,
                    )
                })?;
                ScalarDomain::i64_range(val, val, s)
                    .map_err(|msg| Diagnostic::new(DiagCode::E0002InvalidDomain, msg, None))
            }
        }
        ValType::U32 => {
            if let Some((lhs, rhs)) = s.split_once("..=") {
                let min = lhs.trim().parse::<u32>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid u32 lower bound '{}' in '{s}'", lhs.trim()),
                        None,
                    )
                })?;
                let max = rhs.trim().parse::<u32>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid u32 upper bound '{}' in '{s}'", rhs.trim()),
                        None,
                    )
                })?;
                ScalarDomain::u32_range(min, max, s)
                    .map_err(|msg| Diagnostic::new(DiagCode::E0002InvalidDomain, msg, None))
            } else if s.contains("..") {
                Err(Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!("exclusive range '{s}' is not supported; use inclusive 'min..=max'"),
                    None,
                ))
            } else {
                let val = s.parse::<u32>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid u32 value or range '{s}'"),
                        None,
                    )
                })?;
                ScalarDomain::u32_range(val, val, s)
                    .map_err(|msg| Diagnostic::new(DiagCode::E0002InvalidDomain, msg, None))
            }
        }
        ValType::U8 => {
            if let Some((lhs, rhs)) = s.split_once("..=") {
                let min = lhs.trim().parse::<u8>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid u8 lower bound '{}' in '{s}'", lhs.trim()),
                        None,
                    )
                })?;
                let max = rhs.trim().parse::<u8>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid u8 upper bound '{}' in '{s}'", rhs.trim()),
                        None,
                    )
                })?;
                ScalarDomain::u8_range(min, max, s)
                    .map_err(|msg| Diagnostic::new(DiagCode::E0002InvalidDomain, msg, None))
            } else if s.contains("..") {
                Err(Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!("exclusive range '{s}' is not supported; use inclusive 'min..=max'"),
                    None,
                ))
            } else {
                let val = s.parse::<u8>().map_err(|_| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("invalid u8 value or range '{s}'"),
                        None,
                    )
                })?;
                ScalarDomain::u8_range(val, val, s)
                    .map_err(|msg| Diagnostic::new(DiagCode::E0002InvalidDomain, msg, None))
            }
        }
        other => Err(Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            format!(
                "inline scalar range '{s}' is not supported for non-scalar type '{other}'; use `--domain <file.toml>`"
            ),
            None,
        )),
    }
}

pub fn parse_inline_input_domain(
    raw: &str,
    params: &[SirParam],
) -> Result<InputDomainSpec, Diagnostic> {
    let trimmed = raw.trim();
    if params.is_empty() {
        if trimmed.is_empty() {
            return Ok(InputDomainSpec::Product {
                param_domains: vec![],
            });
        }
        return Err(Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            "target takes 0 parameters, but `--input` bindings were provided",
            None,
        ));
    }

    // Special case: single `List<Scalar>` parameter passed inline like `xs=[1, -2, 3]` or `xs=[]`
    if params.len() == 1
        && let ValType::List(inner) = &params[0].ty
    {
        let rhs = if let Some((k, v)) = trimmed.split_once('=') {
            if k.trim() != params[0].name {
                return Err(Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!("unknown parameter '{}' in `--input`", k.trim()),
                    None,
                ));
            }
            v.trim()
        } else {
            trimmed
        };
        if let Some(body) = rhs.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            let mut items = Vec::new();
            if !body.trim().is_empty() {
                for elem_raw in body.split(',') {
                    let dom = parse_scalar_domain(elem_raw.trim(), inner)?;
                    let mut it = dom.iter_values();
                    if let Some(first) = it.next()
                        && it.next().is_none()
                    {
                        items.push(first);
                    } else {
                        return Err(Diagnostic::new(
                            DiagCode::E0002InvalidDomain,
                            "list literal elements in `--input` must be concrete values",
                            None,
                        ));
                    }
                }
            }
            return Ok(InputDomainSpec::ExplicitPoints {
                param_names: vec![params[0].name.clone()],
                points: vec![vec![SirValue::List(items)]],
                display: format!("{}={rhs}", params[0].name),
            });
        }
    }

    let mut bindings: BTreeMap<String, String> = BTreeMap::new();
    for part in trimmed.split([',', ';']) {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        let Some((name, val_spec)) = p.split_once('=') else {
            if params.len() == 1 && bindings.is_empty() {
                bindings.insert(params[0].name.clone(), p.to_string());
                continue;
            }
            return Err(Diagnostic::new(
                DiagCode::E0002InvalidDomain,
                format!("expected 'param=range_or_value' in `--input`, got '{p}'"),
                None,
            ));
        };
        let key = name.trim().to_string();
        if bindings
            .insert(key.clone(), val_spec.trim().to_string())
            .is_some()
        {
            return Err(Diagnostic::new(
                DiagCode::E0002InvalidDomain,
                format!("duplicate parameter '{key}' in `--input`"),
                None,
            ));
        }
    }

    for key in bindings.keys() {
        if !params.iter().any(|p| &p.name == key) {
            return Err(Diagnostic::new(
                DiagCode::E0002InvalidDomain,
                format!("unknown parameter '{key}' in `--input`"),
                None,
            ));
        }
    }

    let mut param_domains = Vec::with_capacity(params.len());
    for p in params {
        let Some(spec) = bindings.get(&p.name) else {
            return Err(Diagnostic::new(
                DiagCode::E0002InvalidDomain,
                format!(
                    "missing `--input` domain binding for parameter '{}'",
                    p.name
                ),
                None,
            ));
        };
        let dom = parse_scalar_domain(spec, &p.ty)?;
        param_domains.push((p.name.clone(), dom));
    }

    Ok(InputDomainSpec::Product { param_domains })
}

pub fn load_toml_domains(
    module: &SirModule,
    toml_src: &str,
    params: &[SirParam],
    ret_ty: Option<&ValType>,
) -> Result<LoadedDomains, Diagnostic> {
    let parsed: TomlDomainFile = toml::from_str(toml_src).map_err(|e| {
        Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            format!("invalid domain TOML: {e}"),
            None,
        )
    })?;

    if !parsed.inputs.is_empty() && parsed.input_space.is_some() {
        return Err(Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            "domain TOML cannot specify both `[[inputs]]` and `[input_space]`",
            None,
        ));
    }

    let input = if !parsed.inputs.is_empty() {
        let mut points = Vec::with_capacity(parsed.inputs.len());
        for row in &parsed.inputs {
            let mut tuple = Vec::with_capacity(params.len());
            for p in params {
                let Some(val) = row.get(&p.name) else {
                    return Err(Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("`[[inputs]]` entry missing parameter '{}'", p.name),
                        None,
                    ));
                };
                tuple.push(toml_value_to_sir(module, val, &p.ty, &p.name)?);
            }
            points.push(tuple);
        }
        let display = format!("{} explicit point(s)", points.len());
        Some(InputDomainSpec::ExplicitPoints {
            param_names: params.iter().map(|p| p.name.clone()).collect(),
            points,
            display,
        })
    } else if let Some(space) = &parsed.input_space {
        let mut param_domains = Vec::with_capacity(params.len());
        for p in params {
            let Some(spec) = space.get(&p.name) else {
                return Err(Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!("`[input_space]` missing parameter '{}'", p.name),
                    None,
                ));
            };
            param_domains.push((p.name.clone(), parse_scalar_domain(spec, &p.ty)?));
        }
        Some(InputDomainSpec::Product { param_domains })
    } else {
        None
    };

    let output = match (parsed.outputs, ret_ty) {
        (Some(out_val), Some(rty)) => Some(parse_toml_output_domain(module, &out_val, rty)?),
        _ => None,
    };

    let sampling = parsed.sampling.map(|s| {
        let def = SamplingProfile::default();
        SamplingProfile {
            u64_keys: s.ledger_keys.unwrap_or(def.u64_keys),
            balance_min: s.balance_min.unwrap_or(def.balance_min),
            balance_max: s.balance_max.unwrap_or(def.balance_max),
            tx_amounts: s.tx_amounts.unwrap_or(def.tx_amounts),
            list_max_len: s.list_max_len.unwrap_or(def.list_max_len),
        }
    });

    Ok(LoadedDomains {
        input,
        output,
        sampling,
    })
}

fn parse_toml_output_domain(
    module: &SirModule,
    val: &toml::Value,
    ret_ty: &ValType,
) -> Result<OutputDomainSpec, Diagnostic> {
    if let toml::Value::String(s) = val {
        return Ok(OutputDomainSpec::Scalar(parse_scalar_domain(s, ret_ty)?));
    }

    let toml::Value::Table(tbl) = val else {
        return Err(Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            "invalid `[outputs]` section in domain TOML",
            None,
        ));
    };

    if let Some(toml::Value::String(range_s)) = tbl.get("range") {
        return Ok(OutputDomainSpec::Scalar(parse_scalar_domain(
            range_s, ret_ty,
        )?));
    }
    if let (Some(toml::Value::Integer(lo)), Some(toml::Value::Integer(hi))) =
        (tbl.get("min"), tbl.get("max"))
    {
        let s = format!("{lo}..={hi}");
        return Ok(OutputDomainSpec::Scalar(parse_scalar_domain(&s, ret_ty)?));
    }

    // Structured Enum output domain (e.g. `Outcome` with `variants = ["Reject", "Commit"]`, `ledger_keys`, `balance_min`, `balance_max`)
    if let ValType::Enum(eid, ename) = ret_ty {
        let edecl = module.enum_decl(*eid).ok_or_else(|| {
            Diagnostic::new(
                DiagCode::E0002InvalidDomain,
                format!("unknown enum '{ename}'"),
                None,
            )
        })?;
        let variants_arr = tbl
            .get("variants")
            .and_then(|v| v.as_array())
            .ok_or_else(|| {
                Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!("`[outputs]` for enum '{ename}' requires `variants = [...]`"),
                    None,
                )
            })?;

        let mut values = Vec::new();
        let mut variant_names = Vec::new();

        for v_item in variants_arr {
            let vname = v_item.as_str().ok_or_else(|| {
                Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    "variant name in `variants` must be a string",
                    None,
                )
            })?;
            let (vidx, (_, payload_ty)) = edecl
                .variants
                .iter()
                .enumerate()
                .find(|(_, (n, _))| n == vname)
                .ok_or_else(|| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("enum '{ename}' has no variant '{vname}'"),
                        None,
                    )
                })?;
            variant_names.push(vname.to_string());

            match payload_ty {
                None => {
                    values.push(SirValue::Enum {
                        id: *eid,
                        enum_name: ename.clone(),
                        variant_idx: vidx,
                        variant_name: vname.to_string(),
                        payload: None,
                    });
                }
                Some(ValType::Map(kty, vty)) if **kty == ValType::U64 && **vty == ValType::Int => {
                    let keys_arr = tbl
                        .get("ledger_keys")
                        .and_then(|v| v.as_array())
                        .ok_or_else(|| {
                            Diagnostic::new(
                                DiagCode::E0002InvalidDomain,
                                format!(
                                    "`[outputs]` variant '{vname}' requires `ledger_keys = [...]`"
                                ),
                                None,
                            )
                        })?;
                    let mut keys = Vec::with_capacity(keys_arr.len());
                    for k in keys_arr {
                        let ki = k.as_integer().filter(|&x| x >= 0).ok_or_else(|| {
                            Diagnostic::new(
                                DiagCode::E0002InvalidDomain,
                                "`ledger_keys` entries must be non-negative u64 integers",
                                None,
                            )
                        })?;
                        keys.push(ki as u64);
                    }
                    keys.sort_unstable();
                    keys.dedup();

                    let bmin = tbl
                        .get("balance_min")
                        .and_then(|v| v.as_integer())
                        .ok_or_else(|| {
                            Diagnostic::new(
                                DiagCode::E0002InvalidDomain,
                                "`[outputs]` requires `balance_min`",
                                None,
                            )
                        })?;
                    let bmax = tbl
                        .get("balance_max")
                        .and_then(|v| v.as_integer())
                        .ok_or_else(|| {
                            Diagnostic::new(
                                DiagCode::E0002InvalidDomain,
                                "`[outputs]` requires `balance_max`",
                                None,
                            )
                        })?;
                    if bmin > bmax {
                        return Err(Diagnostic::new(
                            DiagCode::E0002InvalidDomain,
                            format!(
                                "empty balance range: balance_min ({bmin}) > balance_max ({bmax})"
                            ),
                            None,
                        ));
                    }

                    let mut maps: Vec<BTreeMap<SirValue, SirValue>> = vec![BTreeMap::new()];
                    for &key in &keys {
                        let mut next_maps =
                            Vec::with_capacity(maps.len() * (bmax - bmin + 1) as usize);
                        for prefix in &maps {
                            for bal in bmin..=bmax {
                                let mut m = prefix.clone();
                                m.insert(SirValue::U64(key), SirValue::Int(BigInt::from(bal)));
                                next_maps.push(m);
                            }
                        }
                        maps = next_maps;
                    }

                    for m in maps {
                        values.push(SirValue::Enum {
                            id: *eid,
                            enum_name: ename.clone(),
                            variant_idx: vidx,
                            variant_name: vname.to_string(),
                            payload: Some(Box::new(SirValue::Map(m))),
                        });
                    }
                }
                Some(other) => {
                    return Err(Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("unsupported enum payload type '{other}' in `[outputs]` generator"),
                        None,
                    ));
                }
            }
        }

        let bmin = tbl
            .get("balance_min")
            .and_then(|v| v.as_integer())
            .unwrap_or(0);
        let bmax = tbl
            .get("balance_max")
            .and_then(|v| v.as_integer())
            .unwrap_or(0);
        let keys_disp = tbl
            .get("ledger_keys")
            .and_then(|v| v.as_array())
            .map(|arr| {
                arr.iter()
                    .filter_map(|x| x.as_integer())
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(",")
            })
            .unwrap_or_default();
        let display = format!(
            "{ename}(variants=[{}], keys=[{keys_disp}], balance={bmin}..={bmax})",
            variant_names.join(",")
        );

        return Ok(OutputDomainSpec::Explicit {
            values,
            exhausts_type: false,
            display,
        });
    }

    Err(Diagnostic::new(
        DiagCode::E0002InvalidDomain,
        format!("unsupported `[outputs]` configuration for return type '{ret_ty}'"),
        None,
    ))
}

fn lookup_enum_variant<'a>(
    module: &'a SirModule,
    eid: EnumId,
    ename: &str,
    vname: &str,
    context: &str,
) -> Result<(usize, &'a str, Option<&'a ValType>), Diagnostic> {
    let edecl = module.enum_decl(eid).ok_or_else(|| {
        Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            format!("unknown enum '{ename}' for '{context}'"),
            None,
        )
    })?;
    let (vidx, (decl_vname, payload_opt)) = edecl
        .variants
        .iter()
        .enumerate()
        .find(|(_, (vn, _))| vn == vname)
        .ok_or_else(|| {
            Diagnostic::new(
                DiagCode::E0002InvalidDomain,
                format!("enum '{ename}' has no variant '{vname}' for '{context}'"),
                None,
            )
        })?;
    Ok((vidx, decl_vname.as_str(), payload_opt.as_ref()))
}

fn unit_enum_from_name(
    module: &SirModule,
    eid: EnumId,
    ename: &str,
    vname: &str,
    context: &str,
    payload_err: impl FnOnce(&str) -> String,
) -> Result<SirValue, Diagnostic> {
    let (vidx, decl_vname, payload_opt) = lookup_enum_variant(module, eid, ename, vname, context)?;
    if payload_opt.is_some() {
        return Err(Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            payload_err(decl_vname),
            None,
        ));
    }
    Ok(SirValue::Enum {
        id: eid,
        enum_name: ename.to_string(),
        variant_idx: vidx,
        variant_name: decl_vname.to_string(),
        payload: None,
    })
}

fn toml_value_to_sir(
    module: &SirModule,
    val: &toml::Value,
    expected: &ValType,
    name: &str,
) -> Result<SirValue, Diagnostic> {
    match (expected, val) {
        (ValType::Bool, toml::Value::Boolean(b)) => Ok(SirValue::Bool(*b)),
        (ValType::Int, toml::Value::Integer(i)) => Ok(SirValue::Int(BigInt::from(*i))),
        (ValType::Int, toml::Value::String(s)) => {
            let n = s.trim().parse::<BigInt>().map_err(|_| {
                Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!("invalid integer string '{s}' for '{name}'"),
                    None,
                )
            })?;
            Ok(SirValue::Int(n))
        }
        (ValType::U64, toml::Value::Integer(i)) if *i >= 0 => Ok(SirValue::U64(*i as u64)),
        (ValType::I64, toml::Value::Integer(i)) => Ok(SirValue::I64(*i)),
        (ValType::I64, toml::Value::String(s)) => {
            let n = s.trim().parse::<i64>().map_err(|_| {
                Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!("invalid i64 string '{s}' for '{name}'"),
                    None,
                )
            })?;
            Ok(SirValue::I64(n))
        }
        (ValType::U32, toml::Value::Integer(i)) if *i >= 0 && *i <= i64::from(u32::MAX) => {
            Ok(SirValue::U32(*i as u32))
        }
        (ValType::U8, toml::Value::Integer(i)) if (0..=255).contains(i) => {
            Ok(SirValue::U8(*i as u8))
        }
        (ValType::Bytes, toml::Value::Array(arr)) => {
            let mut out = Vec::with_capacity(arr.len());
            for (idx, item) in arr.iter().enumerate() {
                match toml_value_to_sir(module, item, &ValType::U8, &format!("{name}[{idx}]"))? {
                    SirValue::U8(b) => out.push(b),
                    other => {
                        return Err(Diagnostic::new(
                            DiagCode::E0002InvalidDomain,
                            format!("expected u8 byte in Bytes '{name}[{idx}]', found {other}"),
                            None,
                        ));
                    }
                }
            }
            Ok(SirValue::Bytes(out))
        }
        (ValType::Bytes, toml::Value::String(s)) => Ok(SirValue::Bytes(s.as_bytes().to_vec())),
        (ValType::Tuple(elem_tys), toml::Value::Array(arr)) => {
            if arr.len() != elem_tys.len() {
                return Err(Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!(
                        "tuple '{name}' expected {} element(s), got {}",
                        elem_tys.len(),
                        arr.len()
                    ),
                    None,
                ));
            }
            let mut items = Vec::with_capacity(arr.len());
            for (idx, (item, ety)) in arr.iter().zip(elem_tys.iter()).enumerate() {
                items.push(toml_value_to_sir(
                    module,
                    item,
                    ety,
                    &format!("{name}[{idx}]"),
                )?);
            }
            Ok(SirValue::Tuple(items))
        }
        (ValType::Option(_), toml::Value::String(s)) if s == "None" => Ok(SirValue::Option(None)),
        (ValType::Option(inner_ty), toml::Value::Table(tbl)) if tbl.len() == 1 => {
            let (k, raw) = tbl.iter().next().unwrap();
            match k.as_str() {
                "None" => {
                    let is_empty_unit = matches!(raw, toml::Value::Boolean(true))
                        || matches!(raw, toml::Value::Table(t) if t.is_empty());
                    if is_empty_unit {
                        Ok(SirValue::Option(None))
                    } else {
                        Err(Diagnostic::new(
                            DiagCode::E0002InvalidDomain,
                            format!(
                                "invalid `None` payload for Option '{name}'; expected `true` or `{{}}`"
                            ),
                            None,
                        ))
                    }
                }
                "Some" => Ok(SirValue::Option(Some(Box::new(toml_value_to_sir(
                    module,
                    raw,
                    inner_ty,
                    &format!("{name}.Some"),
                )?)))),
                other => Err(Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!("unknown Option key '{other}' for '{name}'; expected `Some` or `None`"),
                    None,
                )),
            }
        }
        (ValType::List(elem_ty), toml::Value::Array(arr)) => {
            let mut items = Vec::with_capacity(arr.len());
            for (idx, item) in arr.iter().enumerate() {
                items.push(toml_value_to_sir(
                    module,
                    item,
                    elem_ty,
                    &format!("{name}[{idx}]"),
                )?);
            }
            Ok(SirValue::List(items))
        }
        // `Map<u64, Int>` written either as `[{ id = 1, balance = 1 }, ...]` (plan §4) OR `{ "1" = 1, ... }`!
        (ValType::Map(kty, vty), toml::Value::Array(arr)) => {
            let mut entries = BTreeMap::new();
            for (idx, row) in arr.iter().enumerate() {
                let toml::Value::Table(tbl) = row else {
                    return Err(Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!(
                            "expected `{{ id = ..., balance = ... }}` table in `{name}[{idx}]`"
                        ),
                        None,
                    ));
                };
                let k_raw = tbl.get("id").or_else(|| tbl.get("key")).ok_or_else(|| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("missing `id` (or `key`) in `{name}[{idx}]`"),
                        None,
                    )
                })?;
                let v_raw = tbl
                    .get("balance")
                    .or_else(|| tbl.get("value"))
                    .ok_or_else(|| {
                        Diagnostic::new(
                            DiagCode::E0002InvalidDomain,
                            format!("missing `balance` (or `value`) in `{name}[{idx}]`"),
                            None,
                        )
                    })?;
                let kv = toml_value_to_sir(module, k_raw, kty, &format!("{name}[{idx}].id"))?;
                let vv = toml_value_to_sir(module, v_raw, vty, &format!("{name}[{idx}].balance"))?;
                entries.insert(kv, vv);
            }
            Ok(SirValue::Map(entries))
        }
        (ValType::Map(kty, vty), toml::Value::Table(tbl)) => {
            let mut entries = BTreeMap::new();
            for (k_str, v_raw) in tbl {
                let kv = match kty.as_ref() {
                    ValType::U64 => {
                        let u = k_str.parse::<u64>().map_err(|_| {
                            Diagnostic::new(
                                DiagCode::E0002InvalidDomain,
                                format!("invalid u64 key '{k_str}' in '{name}'"),
                                None,
                            )
                        })?;
                        SirValue::U64(u)
                    }
                    ValType::I64 => {
                        let i = k_str.parse::<i64>().map_err(|_| {
                            Diagnostic::new(
                                DiagCode::E0002InvalidDomain,
                                format!("invalid i64 key '{k_str}' in '{name}'"),
                                None,
                            )
                        })?;
                        SirValue::I64(i)
                    }
                    ValType::U32 => {
                        let u = k_str.parse::<u32>().map_err(|_| {
                            Diagnostic::new(
                                DiagCode::E0002InvalidDomain,
                                format!("invalid u32 key '{k_str}' in '{name}'"),
                                None,
                            )
                        })?;
                        SirValue::U32(u)
                    }
                    ValType::U8 => {
                        let u = k_str.parse::<u8>().map_err(|_| {
                            Diagnostic::new(
                                DiagCode::E0002InvalidDomain,
                                format!("invalid u8 key '{k_str}' in '{name}'"),
                                None,
                            )
                        })?;
                        SirValue::U8(u)
                    }
                    ValType::Int => {
                        let n = k_str.parse::<BigInt>().map_err(|_| {
                            Diagnostic::new(
                                DiagCode::E0002InvalidDomain,
                                format!("invalid Int key '{k_str}' in '{name}'"),
                                None,
                            )
                        })?;
                        SirValue::Int(n)
                    }
                    ValType::Enum(eid, ename) => {
                        unit_enum_from_name(module, *eid, ename, k_str, name, |decl_vname| {
                            format!(
                                "enum variant '{ename}::{decl_vname}' in '{name}' carries a payload and cannot be used as a TOML table map key"
                            )
                        })?
                    }
                    _ => {
                        return Err(Diagnostic::new(
                            DiagCode::E0002InvalidDomain,
                            format!("unsupported TOML table key type '{kty}'"),
                            None,
                        ));
                    }
                };
                let vv = toml_value_to_sir(module, v_raw, vty, &format!("{name}.{k_str}"))?;
                entries.insert(kv, vv);
            }
            Ok(SirValue::Map(entries))
        }
        (ValType::Struct(sid, sname), toml::Value::Table(tbl)) => {
            let sdecl = module.struct_decl(*sid).ok_or_else(|| {
                Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!("unknown struct '{sname}'"),
                    None,
                )
            })?;
            let mut fields = Vec::with_capacity(sdecl.fields.len());
            for (fname, fty) in &sdecl.fields {
                let fraw = tbl.get(fname).ok_or_else(|| {
                    Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("missing field '{fname}' in struct '{sname}' for '{name}'"),
                        None,
                    )
                })?;
                fields.push((
                    fname.clone(),
                    toml_value_to_sir(module, fraw, fty, &format!("{name}.{fname}"))?,
                ));
            }
            Ok(SirValue::Struct {
                id: *sid,
                name: sname.clone(),
                fields,
            })
        }
        (ValType::Enum(eid, ename), toml::Value::String(vname)) => {
            unit_enum_from_name(module, *eid, ename, vname, name, |decl_vname| {
                format!(
                    "enum variant '{ename}::{decl_vname}' for '{name}' requires a payload; use `{{ {decl_vname} = <payload> }}` or `{{ variant = \"{decl_vname}\", value = <payload> }}`"
                )
            })
        }
        (ValType::Enum(eid, ename), toml::Value::Table(tbl)) => {
            if let Some(variant_val) = tbl.get("variant") {
                let toml::Value::String(vname) = variant_val else {
                    return Err(Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!("`variant` in enum '{ename}' for '{name}' must be a string"),
                        None,
                    ));
                };
                let (vidx, decl_vname, payload_opt) =
                    lookup_enum_variant(module, *eid, ename, vname, name)?;
                match (tbl.len(), tbl.get("value"), payload_opt) {
                    (1, _, None) => Ok(SirValue::Enum {
                        id: *eid,
                        enum_name: ename.clone(),
                        variant_idx: vidx,
                        variant_name: decl_vname.to_string(),
                        payload: None,
                    }),
                    (1, _, Some(_)) => Err(Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!(
                            "enum variant '{ename}::{decl_vname}' for '{name}' requires a `value` payload"
                        ),
                        None,
                    )),
                    (2, Some(raw_val), Some(pty)) => {
                        let pv = toml_value_to_sir(
                            module,
                            raw_val,
                            pty,
                            &format!("{name}.{decl_vname}"),
                        )?;
                        Ok(SirValue::Enum {
                            id: *eid,
                            enum_name: ename.clone(),
                            variant_idx: vidx,
                            variant_name: decl_vname.to_string(),
                            payload: Some(Box::new(pv)),
                        })
                    }
                    (2, Some(_), None) => Err(Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!(
                            "unit enum variant '{ename}::{decl_vname}' for '{name}' does not take a `value` payload"
                        ),
                        None,
                    )),
                    _ => Err(Diagnostic::new(
                        DiagCode::E0002InvalidDomain,
                        format!(
                            "invalid enum table for '{ename}' ('{name}'); expected `{{ variant = \"...\" }}` or `{{ variant = \"...\", value = ... }}`"
                        ),
                        None,
                    )),
                }
            } else if tbl.len() == 1 {
                let (vname, raw_val) = tbl.iter().next().unwrap();
                let (vidx, decl_vname, payload_opt) =
                    lookup_enum_variant(module, *eid, ename, vname, name)?;
                match payload_opt {
                    Some(pty) => {
                        let pv = toml_value_to_sir(
                            module,
                            raw_val,
                            pty,
                            &format!("{name}.{decl_vname}"),
                        )?;
                        Ok(SirValue::Enum {
                            id: *eid,
                            enum_name: ename.clone(),
                            variant_idx: vidx,
                            variant_name: decl_vname.to_string(),
                            payload: Some(Box::new(pv)),
                        })
                    }
                    None => {
                        let is_empty_unit = matches!(raw_val, toml::Value::Boolean(true))
                            || matches!(raw_val, toml::Value::Table(t) if t.is_empty());
                        if is_empty_unit {
                            Ok(SirValue::Enum {
                                id: *eid,
                                enum_name: ename.clone(),
                                variant_idx: vidx,
                                variant_name: decl_vname.to_string(),
                                payload: None,
                            })
                        } else {
                            Err(Diagnostic::new(
                                DiagCode::E0002InvalidDomain,
                                format!(
                                    "unit enum variant '{ename}::{decl_vname}' for '{name}' expects `true` or `{{}}` when written as a table"
                                ),
                                None,
                            ))
                        }
                    }
                }
            } else {
                Err(Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!(
                        "invalid enum table for '{ename}' ('{name}'); expected single `{{ Variant = ... }}` entry or `{{ variant = \"...\", value = ... }}`"
                    ),
                    None,
                ))
            }
        }
        (
            ValType::Checked {
                inner,
                pred_id,
                pred_name,
            },
            val,
        ) => {
            let inner_val = toml_value_to_sir(module, val, inner, name)?;
            match evaluate_function(module, *pred_id, std::slice::from_ref(&inner_val), 20_000) {
                Ok((SirValue::Bool(true), _)) => Ok(SirValue::Checked {
                    pred_id: *pred_id,
                    pred_name: pred_name.clone(),
                    value: Box::new(inner_val),
                }),
                Ok((SirValue::Bool(false), _)) => Err(Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!(
                        "TOML input for '{name}' ({inner_val}) violates Checked predicate '{pred_name}'"
                    ),
                    None,
                )),
                other => Err(Diagnostic::new(
                    DiagCode::E0002InvalidDomain,
                    format!(
                        "failed to evaluate Checked predicate '{pred_name}' for '{name}': {other:?}"
                    ),
                    None,
                )),
            }
        }
        _ => Err(Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            format!("type mismatch in TOML input for '{name}': expected {expected}"),
            None,
        )),
    }
}
