use super::*;
use crate::{xpr7, GraphTemplate, InteractionNet};

fn compare(machine: &SerialMachine, bits: &[bool], accept: bool) -> Result<()> {
    let rules = Rules::compile(&machine.system)?;
    let mut net = Net::input(machine, &rules, bits)?;
    let mut reference = InteractionNet::for_system(&machine.system);
    let root = reference.add_root();
    let end = reference.add_agent(machine.end);
    let mut head = reference.agents[end].principal_port;
    for &bit in bits.iter().rev() {
        let digit = reference.add_agent(machine.digits[bit as usize]);
        reference.connect(reference.agents[digit].auxiliary_ports[0], head);
        head = reference.agents[digit].principal_port;
    }
    reference.instantiate(&machine.controller, |_, i| Some([root, head][i]));

    let mut stats = SerialStats::default();
    loop {
        assert_eq!(net.agents, reference.agents.len());
        assert_eq!(net.next.len(), reference.next_pairs.len());
        for (pair, source) in net.next.iter().zip(&reference.next_pairs) {
            let i = reference.agents[source.left_agent].symbol.0;
            let j = reference.agents[source.right_agent].symbol.0;
            assert_eq!(rules.index[(i << 10) | j], pair.rule + 1);
        }
        let count = net.round(&rules)?;
        assert_eq!(count, reference.reduce_round());
        if count == 0 {
            break;
        }
        stats.rounds += 1;
        stats.total_interactions += count;
    }
    let verdict = machine.check_small(bits)?;
    assert_eq!(verdict, (accept, stats));
    assert_eq!(verdict, machine.check(bits)?);
    assert_eq!(verdict, machine.check_standard(bits)?);
    Ok(())
}

#[test]
fn matching_serial_traces() -> Result<()> {
    let machine = SerialMachine::from_compact_table()?;
    compare(&machine, &[], false)?;
    for (body, accept) in [
        (&[0][..], true),
        (&[1, 0, 0, 8, 0, 0][..], true),
        (&[1, 0, 0, 8, 0, 1][..], false),
    ] {
        let bytes = [b"Explicit PTSrk Proof Certificate v7\n", body].concat();
        let mut bits = xpr7::to_bits(&bytes)?;
        compare(&machine, &bits, accept)?;
        bits.push(false);
        compare(&machine, &bits, false)?;
    }
    Ok(())
}

fn matchings(slots: &[usize]) -> Vec<Vec<(usize, usize)>> {
    if slots.is_empty() {
        return vec![vec![]];
    }
    let mut all = vec![];
    for &j in &slots[1..] {
        let others: Vec<_> = slots[1..].iter().copied().filter(|&x| x != j).collect();
        for mut rest in matchings(&others) {
            rest.push((slots[0], j));
            all.push(rest);
        }
    }
    all
}

#[test]
fn all_splices() -> Result<()> {
    // All ways to connect six initial auxiliary ports and two principal
    // endpoints. A splice can meet its own peer, close a loop through other
    // slots or forward a principal to a new pair.
    use TemplatePort::BoundarySlot as Slot;
    let inputs = matchings(&[0, 1, 2, 3, 4, 5, 6, 7]);
    for split in 0..=6 {
        for end in matchings(&[0, 1, 2, 3, 4, 5]) {
            let mut s = InteractionSystem::default();
            let x = s.add_symbol(split);
            let y = s.add_symbol(6 - split);
            let p = s.add_symbol(0);
            let q = s.add_symbol(0);
            s.add_rule(
                x,
                y,
                GraphTemplate {
                    agents: vec![],
                    wires: end.iter().map(|&(i, j)| [Slot(i), Slot(j)]).collect(),
                },
            )
            .unwrap();
            s.add_rule(p, q, GraphTemplate::default()).unwrap();
            let rules = Rules::compile(&s)?;
            let mut net = Net {
                words: vec![ROOT; 2],
                ..Net::default()
            };
            for start in &inputs {
                let mut reference = InteractionNet::for_system(&s);
                let mut full_ports = vec![];
                let mut small_ports = vec![];
                let mut roots = vec![];
                let mut bases = vec![];
                for sym in [x, y, p, q] {
                    let agent = reference.add_agent(sym);
                    roots.push(reference.agents[agent].principal_port);
                    full_ports.extend_from_slice(&reference.agents[agent].auxiliary_ports);
                    let n = s.arities[sym.0];
                    let id = net.allocate(sym.0 as u32, n)?;
                    bases.push(principal(id, sym.0 as u32));
                    small_ports.extend((1..=n).map(|k| id + k as u32));
                }
                full_ports.extend_from_slice(&roots[2..]);
                small_ports.extend_from_slice(&bases[2..]);
                for &(i, j) in start {
                    reference.connect(full_ports[i], full_ports[j]);
                    net.connect(&rules, small_ports[i], small_ports[j])?;
                }
                reference.connect(roots[1], roots[0]);
                net.connect(&rules, bases[1], bases[0])?;
                for _ in 0..3 {
                    assert_eq!(net.round(&rules)?, reference.reduce_round());
                    assert_eq!(net.agents, reference.agents.len());
                }
                assert_eq!(net.agents, 0);
            }
        }
    }
    Ok(())
}

#[test]
fn rejects_unsupported_tables() {
    let mut wide = InteractionSystem::default();
    wide.add_symbol(MAX_ARITY + 1);
    assert!(Rules::compile(&wide).is_err());
    let mut same = InteractionSystem::default();
    let nullary = same.add_symbol(0);
    same.add_rule(nullary, nullary, GraphTemplate::default())
        .unwrap();
    assert!(Rules::compile(&same).is_err());
}

#[test]
fn moved_slot_can_point_back_into_the_pair() -> Result<()> {
    // A fast path replaces two unary agents with one, forwarding
    // both exterior connections. Here the two auxiliary slots are already
    // joined. The result must be a loop on the surviving unary agent.
    use TemplatePort::{AuxiliaryPort, BoundarySlot, PrincipalPort};
    let mut system = InteractionSystem::default();
    let x = system.add_symbol(1);
    let y = system.add_symbol(1);
    system
        .add_rule(
            x,
            y,
            GraphTemplate {
                agents: vec![x],
                wires: vec![
                    [AuxiliaryPort(0, 0), BoundarySlot(1)],
                    [BoundarySlot(0), PrincipalPort(0)],
                ],
            },
        )
        .unwrap();
    let rules = Rules::compile(&system)?;
    assert_ne!((rules.index[(x.0 << 10) | y.0] - 1) as u8, 0);
    let mut net = Net {
        words: vec![ROOT; 2],
        ..Net::default()
    };
    let left = net.allocate(x.0 as u32, 1)?;
    let right = net.allocate(y.0 as u32, 1)?;
    net.connect(&rules, left + 1, right + 1)?;
    net.connect(
        &rules,
        principal(left, x.0 as u32),
        principal(right, y.0 as u32),
    )?;
    assert_eq!(net.round(&rules)?, 1);
    assert_eq!((net.agents, net.next.len()), (1, 0));
    let loops =
        (1..net.words.len()).filter(|&i| net.words[i] == principal(i as u32 - 1, x.0 as u32));
    assert_eq!(loops.count(), 1);
    Ok(())
}

#[test]
fn long_replacements_preserve_every_symbol_and_wire() -> Result<()> {
    use TemplatePort::{AuxiliaryPort as Aux, BoundarySlot as Slot, PrincipalPort as Head};

    // One agent of arity five with two chains of unary agents. Each label is
    // distinct, including those read from the rule beyond the packed plan.
    // The seven-agent shape is specialized. Adding one link exercises the
    // generic fallback with the same six boundary slots.
    for (count, specialized) in [(7, true), (8, false)] {
        let mut system = InteractionSystem::default();
        let x = system.add_symbol(1);
        let y = system.add_symbol(5);
        let agents: Vec<_> = (0..count)
            .map(|i| system.add_symbol(if i == 0 { 5 } else { 1 }))
            .collect();
        let mut wires = vec![
            [Slot(0), Head(0)],
            [Slot(1), Aux(0, 0)],
            [Slot(2), Aux(0, 1)],
            [Slot(5), Aux(0, 4)],
        ];
        for (slot, start, end) in [(3, 1, 4), (4, 4, count)] {
            wires.push([Slot(slot), Head(start)]);
            for i in start..end - 1 {
                wires.push([Aux(i, 0), Head(i + 1)]);
            }
            wires.push([Aux(end - 1, 0), Aux(0, slot - 1)]);
        }
        let graph = GraphTemplate {
            agents: agents.clone(),
            wires,
        };
        system.add_rule(x, y, graph).unwrap();
        let rules = Rules::compile(&system)?;
        assert_eq!((rules.index[(x.0 << 10) | y.0] - 1) as u8 != 0, specialized);

        let mut net = Net {
            words: vec![ROOT; 6],
            ..Net::default()
        };
        let left = net.allocate(x.0 as u32, 1)?;
        let right = net.allocate(y.0 as u32, 5)?;
        net.connect(&rules, left + 1, 0)?;
        for k in 1..=5 {
            net.connect(&rules, right + k, k)?;
        }
        net.connect(
            &rules,
            principal(left, x.0 as u32),
            principal(right, y.0 as u32),
        )?;
        assert_eq!(net.round(&rules)?, 1);
        assert!(net.next.is_empty());
        assert_eq!(net.agents, count);

        // Recover the result through its external wires. Cell addresses
        // may differ depending on which consumed agents were reused.
        let head = |port: usize| {
            let peer = net.words[port];
            assert_ne!(peer & PRINCIPAL, 0);
            (peer & MASK) as usize
        };
        let root = head(0);
        assert_eq!(label(net.words[0]) as usize, agents[0].0);
        for slot in [1, 2, 5] {
            assert_eq!(net.words[slot] as usize, root + slot);
            assert_eq!(net.words[root + slot] as usize, slot);
        }
        for (slot, chain) in [(3, &agents[1..4]), (4, &agents[4..])] {
            let mut port = slot;
            for symbol in chain {
                let base = head(port);
                assert_eq!(label(net.words[port]) as usize, symbol.0);
                port = base + 1;
            }
            assert_eq!(net.words[port] as usize, root + slot);
            assert_eq!(net.words[root + slot] as usize, port);
        }
    }
    Ok(())
}

#[test]
fn compact_capacity() -> Result<()> {
    // At the last usable word we can still allocate nullary agents.
    let mut net = Net {
        words: vec![ROOT; MASK as usize],
        ..Net::default()
    };
    let last = net.allocate(1023, 1)?;
    assert_eq!(last + 1, MASK);
    let p = principal(last, 1023);
    assert_eq!(p & MASK, last);
    assert_eq!(label(p), 1023);
    assert_eq!(net.allocate(5, 0)?, 0);
    assert!(net.allocate(0, 1).unwrap_err().is::<Capacity>());
    net.retire(last, 1);
    assert_eq!(net.allocate(123, 1)?, last);
    Ok(())
}
