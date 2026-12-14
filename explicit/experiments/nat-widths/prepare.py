"""Generate isolated codecs. Run after make -C explicit kernels."""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

project = Path(os.environ.get("XPR6_PROJECT", Path(__file__).resolve().parents[2]))
work = Path(sys.argv[1]).resolve()
work.mkdir(parents=True, exist_ok=True)
title = b"Explicit PTSrk Proof Certificate v6"
trial = title[:-2] + b"e1"

def encode(n, compact):
    if not compact:
        if n < 1 << 15:
            return n.to_bytes(2, "big")
        assert n < 1 << 63
        return (n | 1 << 63).to_bytes(8, "big")
    for bits, size, prefix in [(7, 1, 0), (14, 2, 0x8000), (29, 4, 0xc0000000),
                               (61, 8, 0xe000000000000000)]:
        if n < 1 << bits:
            return (n | prefix).to_bytes(size, "big")
    raise ValueError(n)

def transcode(source, compact_input):
    h = trial if compact_input else title
    assert source.startswith(h + b"\n")
    pos = len(h) + 1
    target = bytearray((title if compact_input else trial) + b"\n")
    values = Counter()

    def byte():
        nonlocal pos
        b = source[pos]
        pos += 1
        target.append(b)
        return b

    def natural():
        nonlocal pos
        first = source[pos]
        if compact_input:
            size, bits = ((1, 7) if first < 128 else (2, 14) if first < 192 else
                          (4, 29) if first < 224 else (8, 61))
        else:
            size, bits = (2, 15) if first < 128 else (8, 63)
        chunk = source[pos:pos + size]
        n = int.from_bytes(chunk, "big") & ((1 << bits) - 1)
        assert encode(n, compact_input) == chunk
        pos += size
        target.extend(encode(n, not compact_input))
        values[n] += 1
        return n

    def term():
        tag = byte()
        if tag in (0, 1, 5):
            natural()
        else:
            assert tag in (2, 3, 4)
            term()
            term()

    for _ in range(natural()):
        while (tag := byte()) != 8:
            if tag in (0, 1, 5, 7):
                natural()
            elif tag in (2, 3):
                term()
                if tag == 2:
                    term()
            elif tag == 6:
                for _ in range(2):
                    term()
                    while byte():
                        natural()
                        term()
            else:
                assert tag == 4
        term()
    assert pos == len(source)
    return bytes(target), values

source = (project / "examples/consistency.xpr").read_bytes()
if not source.startswith(title + b"\n"):
    sys.exit("Set XPR6_PROJECT to the built XPR6 baseline to reproduce the historical comparison.")
result, values = transcode(source, False)
assert transcode(result, True) == (source, values)
(work / "baseline.xpr").write_bytes(source)
(work / "compact.xpr").write_bytes(result)
print(json.dumps(dict(baseline=len(source), compact=len(result), fields=sum(values.values()),
                      largest=max(values), sizes=dict(Counter(len(encode(n, True)) for n in values.elements())),
                      source_sha256=hashlib.sha256(source).hexdigest(),
                      compact_sha256=hashlib.sha256(result).hexdigest()), indent=2), flush=True)

for name, compact in [('baseline', False), ('compact', True)]:
    sample = bytearray((trial if compact else title) + b'\n')
    ranks = [0, 127, 128, 16383, 16384, 2**29-1, 2**29, 2**61-1]
    sample.extend(encode(len(ranks), compact))
    for rank in ranks:
        sample.extend(b'\x00' + encode(rank, compact) + b'\x08\x00' + encode(0, compact))
    (work / (name + '-edges.xpr')).write_bytes(sample)

def replace_function(src, name, new):
    start = src.index('  (func $' + name + ' ')
    end = src.index('\n  ', src.index('\n', start))
    while src[end+3] == ' ':
        end = src.index('\n  ', end+3)
    return src[:start] + new.rstrip() + src[end:]

wat_reader = """  (func $readNat (result i64) (local $head i64) (local $extra i64)
    (local.set $head (i64.load8_u (call $take (i64.const 1))))
    (if (i64.lt_u (local.get $head) (i64.const 128)) (then (return (local.get $head))))
    (if (i64.lt_u (local.get $head) (i64.const 192))
      (then (return (i64.or (i64.shl (i64.and (local.get $head) (i64.const 63)) (i64.const 8))
                            (call $readField (i64.const 1))))))
    (local.set $extra (select (i64.const 3) (i64.const 7) (i64.lt_u (local.get $head) (i64.const 224))))
    (i64.or (i64.shl (i64.and (local.get $head) (i64.const 31))
                     (i64.mul (local.get $extra) (i64.const 8))) (call $readField (local.get $extra))))"""
wat_writer = """  (func $writeNat (param $value i64)
    (if (i64.lt_u (local.get $value) (i64.const 128))
      (then (call $writeField (local.get $value) (i64.const 1)) (return)))
    (if (i64.lt_u (local.get $value) (i64.const 16384))
      (then (call $writeField (i64.or (local.get $value) (i64.const 0x8000)) (i64.const 2)) (return)))
    (if (i64.lt_u (local.get $value) (i64.const 0x20000000))
      (then (call $writeField (i64.or (local.get $value) (i64.const 0xc0000000)) (i64.const 4)) (return)))
    (if (i64.ge_u (local.get $value) (i64.const 0x2000000000000000)) (then unreachable))
    (call $writeField (i64.or (local.get $value) (i64.const 0xe000000000000000)) (i64.const 8)))"""
for unit, name, new in [('checker','readNat',wat_reader), ('elaborator','writeNat',wat_writer)]:
    wat = (project / (unit + '.wat')).read_text()
    wat = replace_function(wat, name, new).replace(title.decode(), trial.decode())
    path = work / (unit + '.wat')
    path.write_text(wat)
    subprocess.run(['wat2wasm', str(path), '-o', str(path.with_suffix('.wasm'))], check=True)

jvm_reader = """fun DataInputStream.readNat() : Nat {
  val head = readUnsignedByte()
  if (head < 128) return head.toLong().toNat()
  if (head < 192) return (((head and 63) shl 8) or readUnsignedByte()).toLong().toNat()
  val high = ((head and 31).toLong() shl 24) or (readUnsignedByte().toLong() shl 16) or readUnsignedShort().toLong()
  return (if (head < 224) high else (high shl 32) or Integer.toUnsignedLong(readInt())).toNat()
}"""
for name in ['baseline','compact']:
    dest = work / name
    dest.mkdir(exist_ok=True)
    src = (project / '_build/kernels/checker.kt').read_text()
    if name == 'compact':
        start = src.index('fun DataInputStream.readNat()')
        end = src.index('\n}', start) + 2
        src = (src[:start] + jvm_reader + src[end:]).replace(title.decode(), trial.decode())
    for file, body in [('Checker.kt', src), ('Nat.kt', (project / 'tools/Nat.kt').read_text())]:
        (dest / file).write_text(body.replace('package ptsrk.explicit', 'package ' + name))
