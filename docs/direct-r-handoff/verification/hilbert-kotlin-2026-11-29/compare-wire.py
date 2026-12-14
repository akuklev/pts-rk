"""Compare both checkers on identical byte streams, including their normal forms."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[4]

RUST = r'''use hilbert::{check, Kind, Normal};
use std::io::{self, BufRead};
fn show(x: Normal) -> String {
    match x {
        Normal::U(ds) => "U".to_owned() + &ds.iter().map(|d| format!("{:02x}", d)).collect::<String>(),
        Normal::Head(i, xs) => format!("v{}({})", i, xs.into_iter().map(show).collect::<Vec<_>>().join(",")),
        Normal::Bind(k,p) => format!("{}({},{})", if k==Kind::Pi {"p"} else {"l"}, show(p.0), show(p.1))
    }
}
fn main() {
    for line in io::stdin().lock().lines() {
        let s=line.unwrap();
        let b=(0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i+2],16).unwrap()).collect::<Vec<_>>();
        println!("{}", check(&b).map(|j| format!("{}:{}",show(j.normal()),show(j.ty()))).unwrap_or("!".into()));
    }
}
'''

KOTLIN = r'''import java.math.BigInteger
import java.util.HexFormat

fun Nat.digits(): String {
    var n = value
    val ds = mutableListOf<Byte>()
    while (n.signum() > 0) {
        val (q, r) = (n - BigInteger.ONE).divideAndRemainder(255.toBigInteger())
        ds += (r.toInt() + 1).toByte()
        n = q
    }
    return HexFormat.of().formatHex(ds.reversed().toByteArray())
}

fun NORMAL.show(): String = when (this) {
    is NORMAL.SORT -> "U" + rank.digits()
    is NORMAL.Head -> "v$index(" + arguments.joinToString(",") { it.show() } + ")"
    is NORMAL.Bind -> (if (kind == Binder.Pi) "p" else "l") + "(" + domain.show() + "," + body.show() + ")"
}

fun main() = generateSequence(::readlnOrNull).forEach { hex ->
    val result = try {
        verify(HexFormat.of().parseHex(hex).inputStream()).show()
    } catch (_: IllegalArgumentException) {
        "!"
    }
    println(result)
}
'''

def field(n):
    digits = []
    while n:
        n, digit = divmod(n - 1, 255)
        digits.append(digit + 1)
    return bytes(reversed(digits))


def atom(tag, fields):
    if tag == 1 or 13 <= tag <= 16:
        arity = 1
    elif tag in (2, 5, 6, 7) or 17 <= tag <= 25:
        arity = 2
    elif 46 <= tag <= 67:
        arity = 4
    else:
        arity = 3
    return bytes([tag]) + b"".join(digits + b"\x00" for digits in fields[:arity])


def corpus():
    cases = [bytes.fromhex(h) for h in ("", "00", "01", "0200", "0100010000",
                                         "0d0001000001070000", "0200000100000d0001000000")]
    cases.extend(bytes([tag]) for tag in range(68, 256))
    leaves = [atom(tag, [b""] * 4) for tag in range(1, 68)]
    cases.extend(f + x + b"\x00" for f in leaves for x in leaves)
    for ranks in ((0, 0, 0, 0), (255, 256, 257, 511), (65280, 65281, 254, 0),
                  (2**64, 2**65, 0, 2**63), (0, 9, 2, 7)):
        cases.extend(atom(tag, list(map(field, ranks))) for tag in range(1, 68))
    for length in (9, 40, 128):
        fields = [b"\xff" * length, b"\x02\x01", b"\x01\x02", b"\xff"]
        cases.extend(atom(tag, fields) for tag in range(1, 68))
    return b"".join(b.hex().encode() + b"\n" for b in cases)


if __name__ == "__main__":
    if len(sys.argv) < 3 or sys.argv[3:] not in ([], ["--eval"]):
        sys.exit("usage: compare-wire.py CHECKED-KOTLIN.jar OUTPUT-DIRECTORY [--eval]")
    jar, out = (Path(p).resolve() for p in sys.argv[1:3])
    out.mkdir(parents=True, exist_ok=True)
    (out / "wire.rs").write_text(RUST)
    with ZipFile(jar) as classes:
        entries = set(classes.namelist())
        packages = {Path(entry).parent for entry in entries
                    if entry.startswith("ptsrk/") and Path(entry).name in {"Judgement.class", "Nat.class"}}
        records = any(str(package / "NormalTerm.class") in entries for package in packages)
    assert packages, "No PTSrk classes in the checker JAR"
    imports = "".join(f"import {'.'.join(p.parts)}.*\n" for p in sorted(packages))
    subject, typ = ("term.eval()", "type.eval()") if sys.argv[3:] else ("normal", "type.normal()")
    show = f'\nfun Judgement.show() = {subject}.show() + ":" + {typ}.show()\n'
    printer = KOTLIN.replace("NORMAL", "NormalTerm" if records else "Normal").replace("SORT", "Sort" if records else "Universe")
    (out / "Wire.kt").write_text(imports + printer + show)
    classpath = os.pathsep.join(filter(None, [str(jar), os.environ.get("CLASSPATH")]))
    rustc = os.environ.get("RUSTC", "rustc")
    java = str(Path(os.environ["JAVA_HOME"]) / "bin/java") if "JAVA_HOME" in os.environ else "java"
    subprocess.run([rustc, "--edition=2021", "--crate-name", "hilbert", "--crate-type=lib",
                    ROOT / "hilbert-rust/hilbert.rs", "-o", "libhilbert.rlib"], cwd=out, check=True)
    subprocess.run([rustc, "--edition=2021", "--extern", "hilbert=libhilbert.rlib", "wire.rs"], cwd=out, check=True)
    subprocess.run([os.environ.get("KOTLINC", "kotlinc"), "-Werror", "-cp", classpath,
                    "Wire.kt", "-d", "wire.jar"], cwd=out, check=True)
    data = corpus()
    expected = subprocess.check_output([out / "wire"], input=data)
    actual = subprocess.check_output([java, "-cp", f"wire.jar{os.pathsep}{classpath}", "WireKt"], cwd=out, input=data)
    if actual != expected:
        for case, k, r in zip(data.splitlines(), actual.splitlines(), expected.splitlines(), strict=True):
            if k != r:
                sys.exit(f"Input {case!r}: Kotlin {k!r}, original checker {r!r}")
        sys.exit("Checker output lengths differ")
    count = len(data.splitlines())
    assert len(actual.splitlines()) == count
    rejected = actual.splitlines().count(b"!")
    print(f"{count} certificates, {count-rejected} accepted, {rejected} rejected")
    print("SHA-256 inputs ", hashlib.sha256(data).hexdigest())
    print("SHA-256 results", hashlib.sha256(actual).hexdigest())
