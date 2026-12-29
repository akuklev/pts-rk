//! Produce the embedded combined table from the canonical interaction graph.
//! The header preserves the serial interface. Each wiring group stores
//! its endpoint pairs once. Label columns supply the inputs and outputs.
#![forbid(unsafe_code)]

use flate2::{read::GzDecoder, write::GzEncoder, Compression};
use serde::Deserialize;
use std::{env, fs::File, io::Write, path::PathBuf};

#[path = "src/tagged/limits.rs"]
mod limits;
use limits::*;

const SOURCE: &str = "../inet/generated/combined_machine.json.gz";

#[derive(Deserialize)]
struct Table {
    format: String,
    symbols: Vec<Symbol>,
    input: serde_json::Value,
    output: serde_json::Value,
    rule_count: usize,
    rules: Vec<Rule>,
}

#[derive(Deserialize, serde::Serialize)]
struct Symbol {
    arity: usize,
}

#[derive(Deserialize)]
struct Rule {
    pair: [u16; 2],
    agents: Vec<u16>,
    wires: Vec<[(isize, usize); 2]>,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!("cargo:rerun-if-changed={SOURCE}");
    println!("cargo:rerun-if-changed=src/tagged/limits.rs");
    let source = GzDecoder::new(File::open(SOURCE)?);
    let table: Table = serde_json::from_reader(source)?;
    assert_eq!(table.format, "pts-rk-inet-v1");
    assert_eq!(table.rule_count, table.rules.len());
    assert!(table.symbols.len() <= MAX_SYMBOLS);
    assert!(table.symbols.iter().all(|s| s.arity <= MAX_ARITY));

    let header = serde_json::to_vec(&serde_json::json!({
        "format": table.format,
        "input": table.input,
        "output": table.output,
        "symbols": table.symbols,
        "rules": [],
    }))?;
    let mut image = Vec::new();
    image.extend(u16::try_from(header.len())?.to_le_bytes());
    image.extend(u16::try_from(table.rule_count)?.to_le_bytes());
    image.extend(header);
    // Group normalized wires first. Labels form a separate, transposed matrix.
    let mut groups = std::collections::BTreeMap::<Vec<u8>, Vec<Vec<u16>>>::new();
    for rule in table.rules {
        let [x, y] = rule.pair;
        assert_ne!(x, y);
        let a = table.symbols[usize::from(x)].arity;
        let b = table.symbols[usize::from(y)].arity;
        assert!(rule.agents.len() <= MAX_REPLACEMENT);
        let mut labels = vec![x.min(y), x.max(y)];
        labels.extend(&rule.agents);
        let mut shape = vec![
            u8::try_from(rule.agents.len())?,
            u8::try_from(rule.wires.len())?,
        ];
        for (i, k) in rule.wires.into_iter().flatten() {
            let code = if i == -1 {
                // Match InteractionSystem::add_rule when swapping the inputs.
                assert!(k < a + b);
                if x < y {
                    k
                } else if k < a {
                    k + b
                } else {
                    k - a
                }
            } else {
                let i = usize::try_from(i)?;
                assert!(k <= table.symbols[usize::from(rule.agents[i])].arity);
                BOUNDARY + i * STRIDE + k
            };
            shape.push(u8::try_from(code)?);
        }
        groups.entry(shape).or_default().push(labels);
    }
    let base = image.len();
    image.extend(0u32.to_le_bytes());
    let mut columns = Vec::new();
    for (shape, rows) in groups {
        image.extend(u16::try_from(rows.len())?.to_le_bytes());
        image.extend(shape);
        for col in 0..rows[0].len() {
            for row in &rows {
                columns.extend(row[col].to_le_bytes());
            }
        }
    }
    let length = u32::try_from(image.len() - base - 4)?;
    image[base..base + 4].copy_from_slice(&length.to_le_bytes());
    image.extend(columns);
    let path = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("combined.pack.gz");
    let mut gzip = GzEncoder::new(File::create(path)?, Compression::best());
    gzip.write_all(&image)?;
    gzip.finish()?;
    Ok(())
}
