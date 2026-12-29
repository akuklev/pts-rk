//! Produce the embedded combined table from the canonical interaction graph.
//! The header preserves the serial interface. Each normalized rule stores
//! two labels, two counts, its output labels and pairs of one-byte endpoints.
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
    for rule in table.rules {
        let [x, y] = rule.pair;
        assert_ne!(x, y);
        let a = table.symbols[usize::from(x)].arity;
        let b = table.symbols[usize::from(y)].arity;
        assert!(rule.agents.len() <= MAX_REPLACEMENT);
        image.extend(x.min(y).to_le_bytes());
        image.extend(x.max(y).to_le_bytes());
        image.push(u8::try_from(rule.agents.len())?);
        image.push(u8::try_from(rule.wires.len())?);
        for agent in &rule.agents {
            image.extend(agent.to_le_bytes());
        }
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
            image.push(u8::try_from(code)?);
        }
    }
    let path = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("combined.pack.gz");
    let mut gzip = GzEncoder::new(File::create(path)?, Compression::best());
    gzip.write_all(&image)?;
    gzip.finish()?;
    Ok(())
}
