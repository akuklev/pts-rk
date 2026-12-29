mod fixtures;

use fixtures::{cast_file, rocq_example, xpr_file};
use pts_rk_runtime::{serial::SerialMachine, xpr7};
use std::sync::LazyLock;

static REFERENCE: LazyLock<SerialMachine> =
    LazyLock::new(|| SerialMachine::from_compact_table().unwrap());
static COMBINED: LazyLock<SerialMachine> =
    LazyLock::new(|| SerialMachine::from_combined_table().unwrap());

fn compare(bits: &[bool]) -> bool {
    let expected = REFERENCE.check_small(bits).unwrap().0;
    assert_eq!(COMBINED.check_small(bits).unwrap().0, expected);
    expected
}

fn write_word(bits: &mut [bool], width: usize, index: usize, value: usize) {
    for j in 0..width {
        bits[index * width + j] = value & (1 << j) != 0;
    }
}

#[test]
fn empty_and_trailing() {
    for (name, counts) in [("empty_file", (5662, 4001)), ("trailing_bit", (103, 103))] {
        let (bits, expected) = rocq_example(name);
        let (verdict, stats) = COMBINED.check_small(&bits).unwrap();
        assert_eq!(verdict, expected);
        assert_eq!((stats.total_interactions, stats.rounds), counts);
        assert_eq!(COMBINED.check(&bits).unwrap(), (verdict, stats));
    }
}

#[test]
#[ignore = "differential checks over the raw bit interface, use release mode"]
fn dispatch_prefix_and_scope() {
    let one = xpr7::to_bits(&xpr_file(&[1, 0, 0, 8, 0, 0])).unwrap();
    assert_eq!(one.len(), 160);
    for position in [0, 4] {
        for tag in 0..64 {
            let mut bits = one.clone();
            write_word(&mut bits, 10, position, tag);
            assert_eq!(compare(&bits), bits == one);
        }
    }
    // A match on the low bits must preserve the invalid upper bits.
    for high in 0..256 {
        let mut bits = one.clone();
        write_word(&mut bits, 10, 0, 57 + 64 * (high & 15));
        write_word(&mut bits, 10, 4, 56 + 64 * (high >> 4));
        assert_eq!(compare(&bits), high == 0);
    }
    for end in 0..one.len() {
        assert!(!compare(&one[..end]));
    }
    let doubled = [one.as_slice(), one.as_slice()].concat();
    for end in one.len() + 1..=doubled.len() {
        assert!(!compare(&doubled[..end]));
    }
    for rank in [0, 1] {
        let bits = xpr7::to_bits(&xpr_file(&[1, 0, 0, 8, 0, rank])).unwrap();
        assert_eq!(compare(&bits), rank == 0);
        for i in 0..bits.len() {
            let mut variant = bits.clone();
            variant[i] = !variant[i];
            compare(&variant);
        }
    }
    for body in [
        &[1, 5, 0, 8, 0, 0][..],
        &[1, 0, 0, 7, 0, 8, 0, 0],
        &[1, 0, 0, 8, 5, 0],
        &[2, 0, 0, 8, 0, 0, 5, 0, 8, 0, 0],
        &[2, 0, 0, 8, 0, 0, 5, 0, 8, 0, 1],
    ] {
        compare(&xpr7::to_bits(&xpr_file(body)).unwrap());
    }
}

#[test]
#[ignore = "large sample of repeated digits, use release mode"]
fn ranks_and_file_lengths() {
    for size in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 31, 32] {
        let mut body = vec![size];
        for i in 0..size {
            body.extend_from_slice(&[0, i % 9, 8, 0, 0]);
        }
        assert!(compare(&xpr7::to_bits(&xpr_file(&body)).unwrap()));
        if size != 0 {
            *body.last_mut().unwrap() = 1;
            assert!(!compare(&xpr7::to_bits(&xpr_file(&body)).unwrap()));
        }
    }
    for rank in [0, 1, 2, 3, 7, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256, 511, 512, 1023] {
        let mut bits = xpr7::to_bits(&xpr_file(&[1, 0, 0, 8, 0, 0])).unwrap();
        write_word(&mut bits, 10, 9, rank);
        assert!(compare(&bits));
        write_word(&mut bits, 10, 13, 1);
        assert!(!compare(&bits));
    }
}

#[test]
#[ignore = "large graphs, use release mode"]
fn shared_calls_and_casts() {
    for mark in [0, 1] {
        let (bits, expected) = rocq_example(["nested_use", "changed_rank"][mark as usize]);
        let cast = xpr7::to_bits(&cast_file(mark)).unwrap();
        for (stream, accept) in [(bits, expected), (cast, mark == 0)] {
            let (verdict, stats) = COMBINED.check_small(&stream).unwrap();
            assert_eq!(verdict, accept);
            assert_eq!(COMBINED.check(&stream).unwrap(), (verdict, stats));
        }
    }
}

#[test]
#[ignore = "full consistency certificate, use release mode"]
fn consistency_and_altered_rank() {
    let mut bits = xpr7::to_bits(include_bytes!("../../explicit/examples/consistency.xpr")).unwrap();
    assert_eq!(bits.len(), 731_880);
    let (accept, stats) = COMBINED.check_small(&bits).unwrap();
    assert!(accept);
    assert_eq!((stats.total_interactions, stats.rounds), (13_952_699, 8_646_451));
    // A one in either postponed bit or the upper half of the first
    // reserved field must force restoration. The reader encounters it
    // after almost the entire bank has been put on the waiting chain.
    for high in [13, 14, 15, 29] {
        let index = 3 * 30 + high;
        assert!(!bits[index]);
        bits[index] = true;
        assert!(!SerialMachine::check_combined(&bits).unwrap().0);
        bits[index] = false;
    }
    write_word(&mut bits, 30, 4 * 6097 + 1, 2);
    assert!(!COMBINED.check_small(&bits).unwrap().0);
}

#[test]
fn adaptive_width_boundaries() {
    // Three entries use 40 words (half-width 6, padded to 7). Five use
    // 64 words (half-width 7). A single rank in the upper half switches
    // the entire bank to its full width, including all earlier entries.
    for (count, half, narrow, wide) in [
        (3, 6, (34_849, 23_717), (41_394, 27_575)),
        (5, 7, (50_618, 33_625), (64_264, 41_232)),
    ] {
        let mut body = vec![count];
        for _ in 0..count {
            body.extend_from_slice(&[0, 0, 8, 0, 0]);
        }
        let source = xpr7::to_bits(&xpr_file(&body)).unwrap();
        let words = 4 * (1 + 3 * count as usize);
        let width = 2 * half;
        assert_eq!(source.len(), words * width);
        for (rank, counts) in [((1 << half) - 1, narrow), (1 << half, wide)] {
            let mut bits = source.clone();
            write_word(&mut bits, width, words - 7, rank);
            let (verdict, stats) = COMBINED.check_small(&bits).unwrap();
            assert!(verdict);
            assert_eq!((stats.total_interactions, stats.rounds), counts);
            write_word(&mut bits, width, words - 3, 1);
            assert!(!COMBINED.check_small(&bits).unwrap().0);
        }
    }
}

#[test]
#[ignore = "exercise a 13-bit half-width, use release mode"]
fn library_restores_postponed_bits() {
    // At 342 declarations the file has 4108 words. The reader can
    // expose eleven bits early but a library needs the full low half.
    let count = 342;
    let mut words = Vec::new();
    for i in 0..count {
        words.extend([57, 0, 3 * count + 1 - 2 * i, 0]);
    }
    words.extend([56, 0, count + 1, 0]);
    for i in 0..count {
        let end = count + 2 * i + 2;
        words.extend([16, 0, end, 0, 8, 0, end + 1, 0]);
    }
    let mut bits = vec![false; 26 * words.len()];
    for (i, &word) in words.iter().enumerate() {
        write_word(&mut bits, 26, i, word);
    }
    for rank in [0, 1 << 11, 1 << 12, 1 << 13] {
        write_word(&mut bits, 26, 4 * (count + 1) + 1, rank);
        assert!(SerialMachine::check_combined(&bits).unwrap().0);
        write_word(&mut bits, 26, words.len() - 3, 1 << 11);
        assert!(!SerialMachine::check_combined(&bits).unwrap().0);
        write_word(&mut bits, 26, words.len() - 3, 0);
    }
}

#[test]
fn no_digits_rejects_in_one_interaction() {
    // An empty stream has no file header. A valid empty library has 24 bits.
    let result = COMBINED.check_small(&[]).unwrap();
    assert!(!result.0);
    assert_eq!((result.1.total_interactions, result.1.rounds), (1, 1));
    assert_eq!(COMBINED.check(&[]).unwrap(), result);
    assert_eq!(SerialMachine::check_combined(&[]).unwrap(), result);
}
