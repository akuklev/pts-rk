//! Serial reduction with one 32-bit word per port.
//!
//! The principal word holds the symbol. Each auxiliary word points to its
//! peer. For a principal facing an auxiliary this is enough to find the
//! principal. For two principals, installing the wire schedules the pair.
//! Since no wire can subsequently access either principal, a missing rule
//! leaves two inert agents, detected at the final single-agent check.

use crate::{
    serial::{SerialMachine, SerialStats},
    InteractionSystem, TemplatePort,
};
use anyhow::{ensure, Context, Result};

const PRINCIPAL: u32 = 1 << 31;
const ROOT: u32 = 0;
const MAX_ARITY: usize = 12;
const MAX_REPLACEMENT: usize = 15;
const MAX_SYMBOLS: usize = 4096;

#[derive(Clone, Copy)]
struct Pair {
    left: u32,
    right: u32,
    rule: u16,
}

// A template endpoint is relative to an agent. The first two bases belong
// to the pair being consumed. The other bases belong to its replacement.
#[derive(Clone, Copy)]
struct Endpoint {
    base: u8,
    offset: u32,
}

impl Endpoint {
    fn compile(port: TemplatePort, split: usize) -> Self {
        let (base, offset) = match port {
            TemplatePort::PrincipalPort(i) => (i + 2, PRINCIPAL),
            TemplatePort::AuxiliaryPort(i, j) => (i + 2, j as u32 + 1),
            TemplatePort::BoundarySlot(i) if i < split => (0, i as u32 + 1),
            TemplatePort::BoundarySlot(i) => (1, (i - split) as u32 + 1),
        };
        Self {
            base: base as u8,
            offset,
        }
    }
}

struct Rule {
    left_arity: usize,
    right_arity: usize,
    agents: Vec<(u32, u8)>,
    wires: Vec<[Endpoint; 2]>,
}

struct Rules {
    width: usize,
    // Zero denotes an absent rule. All other entries index the rules from one.
    index: Vec<u16>,
    table: Vec<Rule>,
}

fn reserved<T>(count: usize) -> Result<Vec<T>> {
    let mut v = Vec::new();
    v.try_reserve_exact(count)
        .context("cannot allocate small checker data")?;
    Ok(v)
}

impl Rules {
    fn compile(system: &InteractionSystem) -> Result<Self> {
        let width = system.arities.len();
        ensure!(
            width <= MAX_SYMBOLS,
            "small checker supports at most {MAX_SYMBOLS} symbols"
        );
        ensure!(
            system.rules.len() <= u16::MAX as usize,
            "small checker supports at most 65535 rules"
        );
        ensure!(
            system.arities.iter().all(|&a| a <= MAX_ARITY),
            "small checker supports auxiliary arities up to {MAX_ARITY}"
        );

        let mut table = reserved(system.rules.len())?;
        let mut index = reserved(width * width)?;
        index.resize(width * width, 0);
        for (&(left, right), graph) in &system.rules {
            // The general scheduler breaks same-symbol ties by allocation ID.
            // Distinct symbols make this order independent of arena recycling.
            ensure!(
                left < right,
                "small checker requires distinct symbols in each active pair"
            );
            ensure!(
                graph.agents.len() <= MAX_REPLACEMENT,
                "small checker supports at most {MAX_REPLACEMENT} agents in a replacement"
            );
            let left_arity = system.arities[left.0];
            let right_arity = system.arities[right.0];
            let mut agents = reserved(graph.agents.len())?;
            for sym in &graph.agents {
                agents.push((sym.0 as u32, system.arities[sym.0] as u8));
            }
            let mut wires = reserved(graph.wires.len())?;
            for wire in &graph.wires {
                wires.push(wire.map(|port| Endpoint::compile(port, left_arity)));
            }
            table.push(Rule {
                left_arity,
                right_arity,
                agents,
                wires,
            });
            index[left.0 * width + right.0] = table.len() as u16;
        }
        Ok(Self {
            width,
            index,
            table,
        })
    }
}

#[derive(Default)]
struct Net {
    // Word zero belongs to the output root. All agent bases are nonzero.
    words: Vec<u32>,
    // Recycle whole agents. A vacant principal word links to the next
    // vacant agent of equal arity. Zero terminates each list.
    free: [u32; MAX_ARITY + 1],
    agents: usize,
    ports: usize,
    current: Vec<Pair>,
    next: Vec<Pair>,
}

impl Net {
    fn allocate(&mut self, symbol: u32, arity: usize) -> Result<u32> {
        let base = self.free[arity];
        let base = if base == 0 {
            let start = self.words.len();
            let size = arity + 1;
            ensure!(
                start <= PRINCIPAL as usize - size,
                "small checker exhausted 31-bit port addresses"
            );
            self.words
                .try_reserve(size)
                .context("cannot grow port arena")?;
            self.words.resize(start + size, 0);
            start as u32
        } else {
            self.free[arity] = self.words[base as usize];
            base
        };
        self.words[base as usize] = symbol;
        self.agents += 1;
        self.ports += arity + 1;
        Ok(base)
    }

    fn retire(&mut self, base: u32, arity: usize) {
        self.words[base as usize] = self.free[arity];
        self.free[arity] = base;
        self.agents -= 1;
        self.ports -= arity + 1;
    }

    fn connect(&mut self, rules: &Rules, a: u32, b: u32) -> Result<()> {
        if a & b & PRINCIPAL == 0 {
            if a & PRINCIPAL == 0 {
                self.words[a as usize] = b;
            }
            if b & PRINCIPAL == 0 {
                self.words[b as usize] = a;
            }
            return Ok(());
        }
        let x = a ^ PRINCIPAL;
        let y = b ^ PRINCIPAL;
        let i = self.words[x as usize] as usize;
        let j = self.words[y as usize] as usize;
        let (left, right, row, column) = if i < j { (x, y, i, j) } else { (y, x, j, i) };
        let code = rules.index[row * rules.width + column];
        if code != 0 {
            self.next
                .try_reserve(1)
                .context("cannot grow active pair queue")?;
            self.next.push(Pair {
                left,
                right,
                rule: code - 1,
            });
        }
        Ok(())
    }

    fn contract(&mut self, rules: &Rules, pair: Pair) -> Result<()> {
        let rule = &rules.table[pair.rule as usize];
        let mut bases = [0; MAX_REPLACEMENT + 2];
        bases[0] = pair.left;
        bases[1] = pair.right;
        for (base, &(symbol, arity)) in bases[2..].iter_mut().zip(&rule.agents) {
            *base = self.allocate(symbol, arity as usize)?;
        }
        for &[a, b] in &rule.wires {
            let x = bases[a.base as usize] + a.offset;
            let y = bases[b.base as usize] + b.offset;
            // Each boundary slot is consumed exactly once. An earlier
            // splice may have changed its peer, so read that peer now.
            let first = if a.base < 2 {
                self.words[x as usize]
            } else {
                x
            };
            if b.base < 2 && first == y {
                // Splicing two already-connected slots closes a wire.
                continue;
            }
            let second = if b.base < 2 {
                self.words[y as usize]
            } else {
                y
            };
            self.connect(rules, first, second)?;
        }
        self.retire(pair.left, rule.left_arity);
        self.retire(pair.right, rule.right_arity);
        Ok(())
    }

    fn round(&mut self, rules: &Rules) -> Result<usize> {
        std::mem::swap(&mut self.current, &mut self.next);
        let count = self.current.len();
        for i in 0..count {
            self.contract(rules, self.current[i])?;
        }
        self.current.clear();
        Ok(count)
    }

    fn input(machine: &SerialMachine, rules: &Rules, bits: &[bool]) -> Result<Self> {
        // One root, a nullary end marker and one unary agent per bit.
        ensure!(
            bits.len() <= (PRINCIPAL as usize - 2) / 2,
            "serial input exceeds the small checker's 31-bit port address space"
        );
        let mut net = Self {
            words: reserved(2 + bits.len() * 2)?,
            ..Self::default()
        };
        net.words.push(ROOT);
        let mut head = net.allocate(machine.end.0 as u32, 0)? | PRINCIPAL;
        for &bit in bits.iter().rev() {
            let digit = machine.digits[bit as usize];
            let base = net.allocate(digit.0 as u32, 1)?;
            net.words[base as usize + 1] = head;
            head = base | PRINCIPAL;
        }
        let mut ids = reserved(machine.controller.agents.len())?;
        for s in &machine.controller.agents {
            ids.push(net.allocate(s.0 as u32, machine.system.arities[s.0])?);
        }
        for wire in &machine.controller.wires {
            let [a, b] = wire.map(|p| match p {
                TemplatePort::PrincipalPort(i) => ids[i] | PRINCIPAL,
                TemplatePort::AuxiliaryPort(i, j) => ids[i] + j as u32 + 1,
                TemplatePort::BoundarySlot(k) => [ROOT, head][k],
            });
            net.connect(rules, a, b)?;
        }
        Ok(net)
    }
}

impl SerialMachine {
    /// Run the serial checker with one 32-bit word per port, reusing retired agents.
    ///
    /// The small backend supports up to 4096 symbols and 65535 rules on distinct
    /// symbol pairs, auxiliary arity at most 12 and at most 15 agents per
    /// replacement. It returns an error for unsupported tables, address exhaustion
    /// or a stuck net. The ordinary [Self::check] remains available for other tables.
    pub fn check_small(&self, bits: &[bool]) -> Result<(bool, SerialStats)> {
        let rules = Rules::compile(&self.system)?;
        let mut net = Net::input(self, &rules, bits)?;
        let mut stats = SerialStats::default();
        loop {
            let count = net.round(&rules)?;
            if count == 0 {
                break;
            }
            stats.total_interactions = stats
                .total_interactions
                .checked_add(count)
                .context("interaction count overflow")?;
            // Every counted round includes at least one interaction.
            stats.rounds += 1;
        }
        let result = net.words[ROOT as usize];
        ensure!(
            net.agents == 1 && net.ports == 1 && result & PRINCIPAL != 0,
            "stuck net after {} interactions ({} agents)",
            stats.total_interactions,
            net.agents
        );
        let symbol = net.words[(result ^ PRINCIPAL) as usize] as usize;
        ensure!(
            symbol == self.accept.0 || symbol == self.reject.0,
            "unexpected output symbol {symbol}"
        );
        Ok((symbol == self.accept.0, stats))
    }
}

#[cfg(test)]
#[path = "smalltests.rs"]
mod smalltests;
