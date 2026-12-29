//! One 32-bit word per auxiliary port. A clear high bit denotes an auxiliary
//! address or the output root. A set high bit carries a 10-bit symbol and
//! a 21-bit arena base. Nullary agents have base zero and no arena words.
//! Their logical count still matters for detecting inert principal pairs.
//! A principal wire either lives in the opposite auxiliary cell or schedules
//! a pair. The latter already contains the plan for its next reduction.

use crate::{
    serial::{SerialMachine, SerialStats},
    InteractionSystem, TemplatePort,
};
use anyhow::{ensure, Context, Result};

mod dispatch;
mod limits;
use limits::*;

#[derive(Debug)]
struct Capacity;

impl std::fmt::Display for Capacity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("compact address space exhausted")
    }
}

impl std::error::Error for Capacity {}

const PRINCIPAL: u32 = 1 << 31;
const ROOT: u32 = 0;
const BITS: u32 = 21;
const MASK: u32 = (1 << BITS) - 1;

#[inline(always)]
fn principal(base: u32, symbol: u32) -> u32 {
    PRINCIPAL | (symbol << BITS) | base
}

#[inline(always)]
fn label(edge: u32) -> u32 {
    (edge ^ PRINCIPAL) >> BITS
}

#[derive(Clone, Copy)]
struct Pair {
    left: u32,
    right: u32,
    rule: u64,
}

impl Pair {
    // Conservative alias check when many boundary slots move.
    // The high bit of a principal endpoint keeps it outside both ranges.
    #[inline(always)]
    fn contains(self, peer: u32, left_arity: u32, right_arity: u32) -> bool {
        peer.wrapping_sub(self.left + 1) < left_arity
            || peer.wrapping_sub(self.right + 1) < right_arity
    }
}

// One byte selects a wiring pattern. Each of the next three 12-bit fields
// supplies a replacement symbol. Longer replacements read additional
// symbols directly from the rule. Pattern zero means general splicing.
#[derive(Clone, Copy)]
struct Plan(u64);

impl Plan {
    fn compile(a: usize, b: usize, agents: &[(u32, u8)], graph: &crate::GraphTemplate) -> Self {
        // Encode an undirected wire as two sorted bytes. Boundary slots are
        // 0..23. The output blocks start at 32, with 16 ports per agent.
        fn encode(port: TemplatePort) -> u8 {
            match port {
                TemplatePort::BoundarySlot(k) => k as u8,
                TemplatePort::PrincipalPort(i) => ((i + 2) * 16) as u8,
                TemplatePort::AuxiliaryPort(i, j) => ((i + 2) * 16 + j + 1) as u8,
            }
        }

        const MAX_PORTS: usize = 2 * MAX_ARITY + dispatch::MAX_OUTPUTS * (MAX_ARITY + 1);
        const _: () = {
            assert!(MAX_SYMBOLS == 1 << (31 - BITS));
            assert!(8 + 12 * dispatch::PACKED_SYMBOLS <= 48);
            assert!(MAX_ARITY < 16 && 32 + 16 * dispatch::MAX_OUTPUTS <= 256);
        };
        if agents.len() > dispatch::MAX_OUTPUTS {
            return Self(0);
        }
        let mut arities = [0; dispatch::MAX_OUTPUTS];
        let mut data = 0u64;
        for (i, &(symbol, arity)) in agents.iter().enumerate() {
            arities[i] = arity;
            if i < dispatch::PACKED_SYMBOLS {
                data |= u64::from(symbol) << (8 + 12 * i);
            }
        }
        let mut wires = [0u16; MAX_PORTS / 2];
        let edges = &mut wires[..graph.wires.len()];
        for (edge, wire) in edges.iter_mut().zip(&graph.wires) {
            let [x, y] = wire.map(encode);
            *edge = u16::from_be_bytes([x.min(y), x.max(y)]);
        }
        edges.sort_unstable();
        let kind = dispatch::identify(a, b, &arities[..agents.len()], edges);
        Self(data | u64::from(kind))
    }

    #[inline(always)]
    fn symbol(self, i: usize) -> u32 {
        debug_assert!(i < dispatch::PACKED_SYMBOLS);
        ((self.0 >> (8 + 12 * i)) & 4095) as u32
    }
}

// A template endpoint is relative to an agent. The first two bases belong
// to the pair being consumed. The other bases belong to its replacement.
#[derive(Clone, Copy)]
struct Endpoint {
    base: u8,
    offset: u32,
}

impl Endpoint {
    fn compile(port: TemplatePort, split: usize, agents: &[(u32, u8)]) -> Self {
        let (base, offset) = match port {
            TemplatePort::PrincipalPort(i) => (i + 2, principal(0, agents[i].0)),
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
    // Zero denotes an absent rule. Store one plus the combined descriptor,
    // with a 16-bit table offset above the 48-bit plan. Both symbol orders
    // have the same entry so lookup need not wait for pair orientation.
    index: Vec<u64>,
    width: usize,
    table: Vec<Rule>,
}

fn reserved<T>(count: usize) -> Result<Vec<T>> {
    let mut v = Vec::new();
    v.try_reserve_exact(count)
        .context("cannot allocate small checker data")?;
    Ok(v)
}

impl Rules {
    #[inline(always)]
    fn active_pair(&self, x: u32, i: u32, y: u32, j: u32) -> Option<Pair> {
        let (left, right) = if i < j { (x, y) } else { (y, x) };
        let code = self.index[i as usize * self.width + j as usize];
        Some(Pair {
            left,
            right,
            rule: code.checked_sub(1)?,
        })
    }

    fn compile(system: &InteractionSystem) -> Result<Self> {
        let width = system.arities.len();
        ensure!(
            system.arities.len() <= MAX_SYMBOLS,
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

        let table = reserved(system.rules.len())?;
        // The two labels are bounded by the actual alphabet size.
        let cells = width * width;
        let mut index = reserved(cells)?;
        index.resize(cells, 0);
        let mut rules = Self {
            index,
            table,
            width,
        };
        for (&(left, right), graph) in &system.rules {
            rules.insert(system, left, right, graph)?;
        }
        Ok(rules)
    }

    fn insert(
        &mut self,
        system: &InteractionSystem,
        left: crate::SymbolId,
        right: crate::SymbolId,
        graph: &crate::GraphTemplate,
    ) -> Result<()> {
        let width = self.width;
        ensure!(self.index[right.0 * width + left.0] == 0, "duplicate rule");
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
            wires.push(wire.map(|port| Endpoint::compile(port, left_arity, &agents)));
        }
        let plan = Plan::compile(left_arity, right_arity, &agents, graph);
        self.table.push(Rule {
            left_arity,
            right_arity,
            agents,
            wires,
        });
        let descriptor = ((self.table.len() as u64 - 1) << 48) + plan.0 + 1;
        self.index[right.0 * width + left.0] = descriptor;
        self.index[left.0 * width + right.0] = descriptor;
        Ok(())
    }
}

#[derive(Default)]
struct Net {
    // Word zero is the output and word one is padding. A non-nullary
    // agent owns the consecutive words base + 1 through base + arity.
    words: Vec<u32>,
    // Recycle whole agents. The first vacant auxiliary links to the next
    // vacant agent of equal arity. Zero terminates each list.
    free: [u32; MAX_ARITY + 1],
    agents: usize,

    current: Vec<Pair>,
    next: Vec<Pair>,
}

impl Net {
    // All generated cases allocating a given arity share one routine.
    // The compiler can specialize the free list and cell size per arity.
    #[inline(always)]
    fn fast_allocate<const ARITY: usize>(&mut self, symbol: u32) -> Result<u32> {
        self.allocate(symbol, ARITY)
    }

    // Both dispatchers pass the label at allocation. In this representation
    // it first enters the net when we connect the principal endpoint.
    #[inline(always)]
    fn allocate(&mut self, _symbol: u32, arity: usize) -> Result<u32> {
        self.agents += 1;
        if arity == 0 {
            return Ok(0);
        }
        let base = self.free[arity];
        if base == 0 {
            return self.fresh(arity);
        }
        self.free[arity] = self.words[base as usize + 1];
        Ok(base)
    }

    #[cold]
    #[inline(never)]
    fn fresh(&mut self, arity: usize) -> Result<u32> {
        let start = self.words.len();
        ensure!(start <= (MASK as usize + 1) - arity, Capacity);
        self.words.try_reserve(arity)?;
        self.words.resize(start + arity, 0);
        Ok(start as u32 - 1)
    }

    #[inline(always)]
    fn retire(&mut self, base: u32, arity: usize) {
        if arity != 0 {
            self.words[base as usize + 1] = self.free[arity];
            self.free[arity] = base;
        }
        self.agents -= 1;
    }

    #[inline(always)]
    fn link_aux(&mut self, port: u32, peer: u32) {
        self.words[port as usize] = peer;
        if peer & PRINCIPAL == 0 {
            self.words[peer as usize] = port;
        }
    }

    #[inline(always)]
    fn connect(&mut self, rules: &Rules, a: u32, b: u32) -> Result<()> {
        if a & PRINCIPAL == 0 {
            self.link_aux(a, b);
        } else if b & PRINCIPAL == 0 {
            self.link_aux(b, a);
        } else {
            let x = a & MASK;
            let y = b & MASK;
            let i = label(a);
            let j = label(b);
            if let Some(pair) = rules.active_pair(x, i, y, j) {
                self.next
                    .try_reserve(1)
                    .context("cannot grow active pair queue")?;
                self.next.push(pair);
            }
        }
        Ok(())
    }

    // Only one wire can form a new active pair here. If the current pair
    // occupies its round alone, pass that successor straight to the next
    // iteration. Otherwise enqueue it with the other pairs for that round.
    #[inline(always)]
    fn successor(
        &mut self,
        rules: &Rules,
        single: bool,
        peer: u32,
        head: u32,
        symbol: u32,
    ) -> Result<Option<Pair>> {
        if single && peer & PRINCIPAL != 0 {
            let other = peer & MASK;
            return Ok(rules.active_pair(other, label(peer), head, symbol));
        }
        self.connect(rules, peer, principal(head, symbol))?;
        Ok(None)
    }

    fn contract(&mut self, rules: &Rules, pair: Pair) -> Result<()> {
        let rule = &rules.table[(pair.rule >> 48) as usize];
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

    // Process a whole wide round, or as many singleton rounds as possible.
    // The dispatcher stays in a hot arm while the next wiring is identical.
    // Each advance counts exactly one reduction, even if its rule changes.
    #[inline(never)]
    fn step(&mut self, rules: &Rules, mut pair: Pair, single: bool) -> Result<usize> {
        let mut steps = 0usize;
        while let Some(next) = self.run_same(rules, pair, single, &mut steps)? {
            pair = next;
        }
        Ok(steps)
    }

    #[inline(always)]
    fn advance(
        &mut self,
        single: bool,
        steps: &mut usize,
        next: Option<Pair>,
    ) -> Result<Option<Pair>> {
        *steps = steps.checked_add(1).context("interaction count overflow")?;
        if next.is_some() {
            return Ok(next);
        }
        if single && self.next.len() == 1 {
            return Ok(self.next.pop());
        }
        if !single && *steps < self.current.len() {
            return Ok(Some(self.current[*steps]));
        }
        Ok(None)
    }

    fn round(&mut self, rules: &Rules) -> Result<usize> {
        std::mem::swap(&mut self.current, &mut self.next);
        let count = self.current.len();
        if count > 0 {
            self.step(rules, self.current[0], false)?;
        }
        self.current.clear();
        Ok(count)
    }

    fn input(machine: &SerialMachine, rules: &Rules, bits: &[bool]) -> Result<Self> {
        // The end marker occupies no words. Each bit consumes one auxiliary.
        ensure!(
            bits.len() <= MASK as usize - 3,
            "serial input exceeds the small checker's 21-bit compact address space"
        );
        let mut net = Self {
            words: reserved(3 + bits.len())?,
            ..Self::default()
        };
        net.words.push(ROOT);
        net.words.push(ROOT);
        let mut head = principal(net.allocate(machine.end.0 as u32, 0)?, machine.end.0 as u32);
        for &bit in bits.iter().rev() {
            let digit = machine.digits[bit as usize];
            let base = net.words.len() as u32 - 1;
            net.words.push(head);
            head = principal(base, digit.0 as u32);
        }
        net.agents += bits.len();
        let mut ids = reserved(machine.controller.agents.len())?;
        for s in &machine.controller.agents {
            ids.push(net.allocate(s.0 as u32, machine.system.arities[s.0])?);
        }
        for wire in &machine.controller.wires {
            let [a, b] = wire.map(|p| match p {
                TemplatePort::PrincipalPort(i) => {
                    principal(ids[i], machine.controller.agents[i].0 as u32)
                }
                TemplatePort::AuxiliaryPort(i, j) => ids[i] + j as u32 + 1,
                TemplatePort::BoundarySlot(k) => [ROOT, head][k],
            });
            net.connect(rules, a, b)?;
        }
        Ok(net)
    }
}

impl SerialMachine {
    /// Run the serial checker with one 32-bit word per auxiliary port for
    /// up to 1024 symbols. If a larger symbol table or arena is needed,
    /// run the standard backend from the original immutable input.
    ///
    /// The small backend supports up to 4096 symbols and 65535 rules on distinct
    /// symbol pairs, auxiliary arity at most 12 and at most 15 agents per
    /// replacement. It returns an error for unsupported tables, address exhaustion
    /// or a stuck net. The ordinary [Self::check] remains available for other tables.
    pub fn check_small(&self, bits: &[bool]) -> Result<(bool, SerialStats)> {
        if self.system.arities.len() > MAX_SYMBOLS || bits.len() > MASK as usize - 3 {
            return self.check_standard(bits);
        }
        match self.check_dense(bits) {
            Err(e) if e.is::<Capacity>() => self.check_standard(bits),
            result => result,
        }
    }

    fn check_dense(&self, bits: &[bool]) -> Result<(bool, SerialStats)> {
        let rules = Rules::compile(&self.system)?;
        self.checked_with(bits, &rules)
    }

    fn checked_with(&self, bits: &[bool], rules: &Rules) -> Result<(bool, SerialStats)> {
        let mut net = Net::input(self, rules, bits)?;
        let mut stats = SerialStats::default();
        while !net.next.is_empty() {
            let (count, rounds) = if net.next.len() == 1 {
                let pair = net.next.pop().unwrap();
                let steps = net.step(rules, pair, true)?;
                (steps, steps)
            } else {
                (net.round(rules)?, 1)
            };
            stats.total_interactions = stats
                .total_interactions
                .checked_add(count)
                .context("interaction count overflow")?;
            // Every counted round includes at least one interaction.
            stats.rounds += rounds;
        }
        // SerialMachine validates that both verdict symbols are nullary,
        // so checking the sole remaining symbol suffices.
        let result = net.words[ROOT as usize];
        ensure!(
            net.agents == 1 && result & PRINCIPAL != 0,
            "stuck net after {} interactions ({} agents)",
            stats.total_interactions,
            net.agents
        );
        let symbol = label(result) as usize;
        ensure!(
            symbol == self.accept.0 || symbol == self.reject.0,
            "unexpected output symbol {symbol}"
        );
        Ok((symbol == self.accept.0, stats))
    }
}

#[cfg(test)]
#[path = "taggedtests.rs"]
mod taggedtests;

impl SerialMachine {
    // The compressed image starts with the JSON interface followed by
    // normalized wiring groups. A boundary slot fits in 0..24. Remaining endpoints
    // occupy blocks of thirteen ports, one per output agent. Validate each
    // shape once and check that all labelings fit the shape.
    fn packed(fast: bool) -> Result<(Self, Option<Rules>)> {
        use std::io::Read;
        let mut bytes = vec![];
        flate2::read::GzDecoder::new(
            &include_bytes!(concat!(env!("OUT_DIR"), "/combined.pack.gz"))[..],
        )
        .read_to_end(&mut bytes)?;
        Self::read_image(&bytes, fast)
    }

    fn read_image(mut data: &[u8], fast: bool) -> Result<(Self, Option<Rules>)> {
        use crate::{GraphTemplate, SymbolId};
        use std::io::Read;
        use TemplatePort::*;

        fn word(data: &mut &[u8]) -> Result<usize> {
            let mut k = [0; 2];
            data.read_exact(&mut k)?;
            Ok(u16::from_le_bytes(k) as usize)
        }
        fn port(k: u8) -> TemplatePort {
            let i = k as usize;
            if i < BOUNDARY {
                return BoundarySlot(i);
            }
            let agent = (i - BOUNDARY) / STRIDE;
            match (i - BOUNDARY) % STRIDE {
                0 => PrincipalPort(agent),
                n => AuxiliaryPort(agent, n - 1),
            }
        }
        let length = word(&mut data)?;
        let count = word(&mut data)?;
        let mut machine = Self::from_json(data.split_off(..length).context("short header")?)?;
        let system = &mut machine.system;
        ensure!(
            system.rules.is_empty(),
            "expected an interface without rules"
        );
        let mut compiled = fast.then(|| Rules::compile(system)).transpose()?;
        if let Some(ref mut rules) = compiled {
            rules.table.try_reserve_exact(count)?;
        }
        // Wires and labels occupy separate regions. One group shares
        // a list of endpoints. Each label position has its own column.
        let mut length = [0; 4];
        data.read_exact(&mut length)?;
        let mut shapes = data
            .split_off(..u32::from_le_bytes(length) as usize)
            .context("short wiring list")?;
        let mut remaining = count;
        while remaining != 0 {
            let n = word(&mut shapes)?;
            ensure!(n > 0 && n <= remaining, "invalid group length");
            remaining -= n;
            let mut size = [0; 2];
            shapes.read_exact(&mut size)?;
            let agents = size[0] as usize;
            ensure!(agents <= MAX_REPLACEMENT, "oversized replacement");
            let mut graph = GraphTemplate::default();
            for _ in 0..size[1] {
                let mut wire = [0; 2];
                shapes.read_exact(&mut wire)?;
                graph.wires.push(wire.map(port));
            }
            let columns = data
                .split_off(..2 * n * (agents + 2))
                .context("short label matrix")?;
            // The first row validates every endpoint. Another labeling
            // has the identical set of ports exactly when the boundary
            // length and all output arities match. Input arities may
            // split that boundary differently; insert compiles each split.
            let mut arities = [0; MAX_REPLACEMENT];
            let mut boundary = 0;
            for row in 0..n {
                let symbol = |column: usize| -> Result<SymbolId> {
                    let i = 2 * (column * n + row);
                    let x = u16::from_le_bytes([columns[i], columns[i + 1]]) as usize;
                    ensure!(x < system.arities.len(), "invalid symbol");
                    Ok(SymbolId(x))
                };
                let left = symbol(0)?;
                let right = symbol(1)?;
                let width = system.arities[left.0] + system.arities[right.0];
                if row == 0 {
                    boundary = width;
                }
                ensure!(width == boundary, "inconsistent boundary");
                graph.agents.clear();
                for (i, arity) in arities[..agents].iter_mut().enumerate() {
                    let x = symbol(i + 2)?;
                    if row == 0 {
                        *arity = system.arities[x.0];
                    }
                    ensure!(
                        *arity == system.arities[x.0],
                        "inconsistent replacement arity"
                    );
                    graph.agents.push(x);
                }
                if let Some(ref mut rules) = compiled {
                    if row == 0 {
                        system
                            .validate_graph(&graph, boundary)
                            .map_err(anyhow::Error::msg)?;
                    }
                    rules.insert(system, left, right, &graph)?;
                } else {
                    system
                        .add_rule(
                            left,
                            right,
                            GraphTemplate {
                                agents: graph.agents.clone(),
                                wires: graph.wires.clone(),
                            },
                        )
                        .map_err(anyhow::Error::msg)?;
                }
            }
        }
        ensure!(shapes.is_empty(), "trailing wiring data");
        ensure!(data.is_empty(), "trailing rule data");
        Ok((machine, compiled))
    }

    /// Recover the full combined system for ordinary reduction or inspection.
    pub fn from_combined_table() -> Result<Self> {
        Ok(Self::packed(false)?.0)
    }

    /// Load the embedded combined checker and reduce one serial input.
    pub fn check_combined(bits: &[bool]) -> Result<(bool, SerialStats)> {
        CombinedChecker::load()?.check(bits)
    }
}

/// A reusable combined checker. Only the serial interface and compiled
/// rules stay live. Each call to [Self::check] allocates its own graph.
pub struct CombinedChecker {
    header: SerialMachine,
    rules: Rules,
}

impl CombinedChecker {
    /// Validate and compile the packed table one wiring group at a time.
    pub fn load() -> Result<Self> {
        let (header, rules) = SerialMachine::packed(true)?;
        Ok(Self {
            header,
            rules: rules.context("missing compiled table")?,
        })
    }

    /// Check the serial stream. An oversized graph can restart on the
    /// standard backend using the original input and reconstructed table.
    pub fn check(&self, bits: &[bool]) -> Result<(bool, SerialStats)> {
        self.check_with_limit(bits, MASK as usize - 3)
    }

    fn check_with_limit(&self, bits: &[bool], limit: usize) -> Result<(bool, SerialStats)> {
        if bits.len() <= limit {
            match self.header.checked_with(bits, &self.rules) {
                Err(e) if e.is::<Capacity>() => (),
                result => return result,
            }
        }
        SerialMachine::from_combined_table()?.check_standard(bits)
    }
}
