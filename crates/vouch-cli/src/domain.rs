use std::collections::BTreeMap;

use num_bigint::BigInt;
use serde::Deserialize;

use vouch_explore::{InputDomainSpec, ScalarDomain, SirValue};
use vouch_front::ast::ValType;
use vouch_front::span::{DiagCode, Diagnostic};
use vouch_sir::SirParam;

#[derive(Debug, Deserialize)]
struct TomlDomainFile {
    #[serde(default)]
    inputs: Vec<toml::Table>,
    #[serde(default)]
    input_space: Option<BTreeMap<String, String>>,
    #[serde(default)]
    outputs: Option<TomlOutputSection>,
}

#[derive(Debug, Deserialize)]
#[serde(untagged)]
enum TomlOutputSection {
    RangeStr(String),
    Table {
        range: Option<String>,
        min: Option<i64>,
        max: Option<i64>,
    },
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

    let mut bindings: BTreeMap<String, String> = BTreeMap::new();
    for part in trimmed.split([',', ';']) {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        let Some((name, val_spec)) = p.split_once('=') else {
            // Convenience: if target has 1 parameter and user wrote `--input '-16..=16'`, bind directly!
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
    toml_src: &str,
    params: &[SirParam],
    ret_ty: Option<&ValType>,
) -> Result<(Option<InputDomainSpec>, Option<ScalarDomain>), Diagnostic> {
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

    let input_dom = if !parsed.inputs.is_empty() {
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
                tuple.push(toml_value_to_sir(val, &p.ty, &p.name)?);
            }
            points.push(tuple);
        }
        Some(InputDomainSpec::ExplicitPoints {
            param_names: params.iter().map(|p| p.name.clone()).collect(),
            points,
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

    let output_dom = match (parsed.outputs, ret_ty) {
        (Some(TomlOutputSection::RangeStr(s)), Some(rty)) => Some(parse_scalar_domain(&s, rty)?),
        (Some(TomlOutputSection::Table { range: Some(s), .. }), Some(rty)) => {
            Some(parse_scalar_domain(&s, rty)?)
        }
        (
            Some(TomlOutputSection::Table {
                range: None,
                min: Some(lo),
                max: Some(hi),
            }),
            Some(rty),
        ) => {
            let s = format!("{lo}..={hi}");
            Some(parse_scalar_domain(&s, rty)?)
        }
        (Some(_), None) => None,
        (None, _) => None,
        _ => {
            return Err(Diagnostic::new(
                DiagCode::E0002InvalidDomain,
                "invalid `[outputs]` section in domain TOML; specify `range = \"min..=max\"` or `min`/`max`",
                None,
            ));
        }
    };

    Ok((input_dom, output_dom))
}

fn toml_value_to_sir(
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
                    format!("invalid integer string '{s}' for parameter '{name}'"),
                    None,
                )
            })?;
            Ok(SirValue::Int(n))
        }
        (ValType::U64, toml::Value::Integer(i)) if *i >= 0 => Ok(SirValue::U64(*i as u64)),
        _ => Err(Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            format!("type mismatch in TOML input for '{name}': expected {expected}"),
            None,
        )),
    }
}
