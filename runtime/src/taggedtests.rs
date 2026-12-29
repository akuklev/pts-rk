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
            assert_eq!(rules.index[i * rules.width + j], pair.rule + 1);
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
    assert_ne!((rules.index[x.0 * rules.width + y.0] - 1) as u8, 0);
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
        assert_eq!(
            (rules.index[x.0 * rules.width + y.0] - 1) as u8 != 0,
            specialized
        );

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

#[test]
fn repeated_pattern_respects_rounds_and_reloads_symbols() -> Result<()> {
    // All four rules have the same wiring. Each steps through a chain
    // of unary agents. Only the replacement label changes at each step.
    use TemplatePort::{AuxiliaryPort, BoundarySlot, PrincipalPort};
    let mut system = InteractionSystem::default();
    let digit = system.add_symbol(1);
    let states: Vec<_> = (0..5).map(|_| system.add_symbol(1)).collect();
    for pair in states.windows(2) {
        system
            .add_rule(
                digit,
                pair[0],
                GraphTemplate {
                    agents: vec![pair[1]],
                    wires: vec![
                        [BoundarySlot(0), PrincipalPort(0)],
                        [BoundarySlot(1), AuxiliaryPort(0, 0)],
                    ],
                },
            )
            .unwrap();
    }
    let rules = Rules::compile(&system)?;
    for width in [1, 3] {
        let mut net = Net {
            words: vec![ROOT; 2 * width],
            ..Net::default()
        };
        for i in 0..width {
            let mut head = i as u32;
            for _ in 0..4 {
                let base = net.allocate(digit.0 as u32, 1)?;
                net.connect(&rules, base + 1, head)?;
                head = principal(base, digit.0 as u32);
            }
            let state = states[0].0 as u32;
            let base = net.allocate(state, 1)?;
            net.connect(&rules, base + 1, (width + i) as u32)?;
            net.connect(&rules, principal(base, state), head)?;
        }
        if width == 1 {
            let pair = net.next.pop().unwrap();
            assert_eq!(net.step(&rules, pair, true)?, 4);
        } else {
            for _ in 0..4 {
                assert_eq!(net.round(&rules)?, width);
            }
        }
        assert!(net.next.is_empty());
        assert_eq!(net.agents, width);
        for i in 0..width {
            let head = net.words[i];
            assert_eq!(label(head) as usize, states[4].0);
            let port = (head & MASK) + 1;
            assert_eq!(net.words[width + i], port);
            assert_eq!(net.words[port as usize] as usize, width + i);
        }
    }
    Ok(())
}

#[test]
fn direct_splice_preserves_reused_auxiliaries() -> Result<()> {
    use TemplatePort::{AuxiliaryPort as Aux, BoundarySlot as Slot, PrincipalPort as Head};
    for [splice, head, first, second] in [[0, 2, 4, 1], [1, 2, 0, 4], [0, 4, 2, 1]] {
        let mut system = InteractionSystem::default();
        let x = system.add_symbol(2);
        let y = system.add_symbol(3);
        let z = system.add_symbol(2);
        system
            .add_rule(
                x,
                y,
                GraphTemplate {
                    agents: vec![z],
                    wires: vec![
                        [Slot(splice), Slot(3)],
                        [Slot(head), Head(0)],
                        [Slot(first), Aux(0, 0)],
                        [Slot(second), Aux(0, 1)],
                    ],
                },
            )
            .unwrap();
        let rules = Rules::compile(&system)?;
        assert_ne!((rules.index[x.0 * rules.width + y.0] - 1) as u8, 0);
        let mut net = Net {
            words: vec![ROOT; 5],
            ..Net::default()
        };
        let left = net.allocate(x.0 as u32, 2)?;
        let right = net.allocate(y.0 as u32, 3)?;
        for (i, port) in [left + 1, left + 2, right + 1, right + 2, right + 3]
            .into_iter()
            .enumerate()
        {
            net.connect(&rules, port, i as u32)?;
        }
        net.connect(
            &rules,
            principal(left, x.0 as u32),
            principal(right, y.0 as u32),
        )?;
        assert_eq!(net.round(&rules)?, 1);
        assert!(net.next.is_empty());
        assert_eq!(net.agents, 1);
        assert_eq!(net.words[splice], 3);
        assert_eq!(net.words[3], splice as u32);
        assert_eq!(net.words[head], principal(left, z.0 as u32));
        for (port, peer) in [(left + 1, first), (left + 2, second)] {
            assert_eq!(net.words[peer], port);
            assert_eq!(net.words[port as usize], peer as u32);
        }
    }
    Ok(())
}

#[test]
fn packed_interface_and_all_rules_match_json() -> Result<()> {
    let source = SerialMachine::from_gzip(
        &include_bytes!("../../inet/generated/combined_machine.json.gz")[..],
    )?;
    let restored = SerialMachine::from_combined_table()?;
    let (header, compiled) = SerialMachine::packed(true)?;
    let compiled = compiled.unwrap();
    for m in [&restored, &header] {
        assert_eq!(m.digits, source.digits);
        assert_eq!(m.end, source.end);
        assert_eq!(m.accept, source.accept);
        assert_eq!(m.reject, source.reject);
        assert_eq!(m.controller.agents, source.controller.agents);
        assert_eq!(m.controller.wires, source.controller.wires);
        assert_eq!(m.system.arities, source.system.arities);
    }
    assert!(header.system.rules.is_empty());
    assert_eq!(source.system.rules.len(), restored.system.rules.len());
    assert_eq!(source.system.rules.len(), compiled.table.len());
    let reference = Rules::compile(&source.system)?;
    assert_eq!(compiled.index.len(), source.system.arities.len().pow(2));
    for (a, b) in reference.index.iter().zip(&compiled.index) {
        assert_eq!(*a == 0, *b == 0);
    }
    for (&(x, y), graph) in &source.system.rules {
        let copy = &restored.system.rules[&(x, y)];
        assert_eq!(graph.agents, copy.agents);
        assert_eq!(graph.wires, copy.wires);
        let i = x.0 * compiled.width + y.0;
        let j = y.0 * compiled.width + x.0;
        let a = reference.index[i] - 1;
        let b = compiled.index[i] - 1;
        assert_eq!(compiled.index[i], compiled.index[j]);
        assert_eq!(a & ((1 << 48) - 1), b & ((1 << 48) - 1));
        let p = &reference.table[(a >> 48) as usize];
        let q = &compiled.table[(b >> 48) as usize];
        assert_eq!((p.left_arity, p.right_arity), (q.left_arity, q.right_arity));
        assert_eq!(p.agents, q.agents);
        assert_eq!(p.wires.len(), q.wires.len());
        for (u, v) in p.wires.iter().flatten().zip(q.wires.iter().flatten()) {
            assert_eq!((u.base, u.offset), (v.base, v.offset));
        }
    }
    Ok(())
}

#[test]
fn packed_capacity_fallback_matches_direct_and_reference() -> Result<()> {
    let source = SerialMachine::from_gzip(
        &include_bytes!("../../inet/generated/combined_machine.json.gz")[..],
    )?;
    let mut bits = xpr7::to_bits(b"Explicit PTSrk Proof Certificate v7\n\0")?;
    let checker = CombinedChecker::load()?;
    for accepted in [true, false] {
        let reference = source.check(&bits)?;
        assert_eq!(reference.0, accepted);
        assert_eq!(SerialMachine::check_combined(&bits)?, reference);
        assert_eq!(checker.check(&bits)?, reference);
        assert_eq!(checker.check_with_limit(&bits, 0)?, reference);
        bits.push(true);
    }
    Ok(())
}

#[test]
fn shared_wiring_allows_a_different_split_but_requires_the_same_ports() -> Result<()> {
    // Symbols 1 and 2 have one auxiliary. The others have none.
    let header = br#"{
        "format":"pts-rk-inet-v1","rules":[],
        "symbols":[{"arity":0},{"arity":1},{"arity":1},{"arity":0},{"arity":0}],
        "input":{"digits":[1,2],"end":0,
                 "controller":{"agents":[],"wires":[[[-1,0],[-1,1]]]}},
        "output":{"accept":{"agents":[3],"wires":[[[-1,0],[0,0]]]},
                  "reject":{"agents":[4],"wires":[[[-1,0],[0,0]]]}}
    }"#;
    let mut image = (header.len() as u16).to_le_bytes().to_vec();
    image.extend(2u16.to_le_bytes());
    image.extend(header);
    image.extend(6u32.to_le_bytes());
    // Two rows, one replacement, one wire from the boundary to its principal.
    image.extend([2, 0, 1, 1, 0, BOUNDARY as u8]);
    let offset = image.len();
    // In the first row the right input provides the slot, in the second the left.
    for id in [0u16, 1, 2, 3, 3, 4] {
        image.extend(id.to_le_bytes());
    }
    for fast in [false, true] {
        SerialMachine::read_image(&image, fast)?;
        for (index, bad) in [(1, 0), (5, 1), (5, 5)] {
            let mut changed = image.clone();
            changed[offset + 2 * index] = bad;
            assert!(SerialMachine::read_image(&changed, fast).is_err());
        }
        assert!(SerialMachine::read_image(&image[..image.len() - 1], fast).is_err());
    }
    Ok(())
}
