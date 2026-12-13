import java.io.DataInputStream
import ptsrk.explicit.cli.Nat
import ptsrk.explicit.typechecker.*
import ptsrk.explicit.typechecker.Term.*
import ptsrk.explicit.typechecker.matchesAfterWeakening
import ptsrk.explicit.elaborator.substitute

// Intermediate product ranks can exceed the largest XPR5 literal.
val maxWord = Nat(Long.MAX_VALUE)
val wideRank = maxWord + 1
val rankVerifier = Verifier()
rankVerifier.withBinder(Sort(maxWord)) {
    val sort = Proof.Sort(Nat.ZERO)
    val domain = Proof.Pi(Proof.Var(Nat.ZERO), sort)
    val underBinder = Proof.Pi(Proof.Var(Nat(1)), sort)
    check(rankVerifier.verifyProof(domain, null).rank == wideRank)
    check(rankVerifier.verifyProof(Proof.Pi(sort, underBinder), null).rank == wideRank)
    check(rankVerifier.verifyProof(Proof.Pi(domain, underBinder), null).rank == wideRank + 1)
}

// A small shared tree can have an unfolded volume greater than a machine word.
var tree: Term = Sort(Nat.ZERO)
repeat(63) { tree = App(tree, tree) }
check(tree.volume == maxWord + maxWord + 1)
check(tree.volume - maxWord - 1 == maxWord)
check(runCatching { tree.volume.toLong() }.exceptionOrNull() is IllegalArgumentException)

// The lambda domain is outside its binder. Substitution lifts the free
// argument only in the body and keeps the bound occurrence at index zero.
val body = Lam(Var(Nat.ZERO), App(Var(Nat(1)), Var(Nat.ZERO)))
val result = body.substitute(Var(Nat(2)))
check(result == Lam(Var(Nat(2)), App(Var(Nat(3)), Var(Nat.ZERO))))
check(!matchesAfterWeakening(Global(Nat.ZERO), Var(Nat.ZERO), Nat.ZERO, Nat.ZERO))

// Verify already-decoded proofs without consulting any input stream.
val verifier = Verifier()
val stdin = System.`in`
try {
    System.setIn(object : java.io.InputStream() {
        override fun read(): Int = error("Verifier tried to read stdin")
    })
    verifier.verifyAndRegisterEntry(Sort(Nat.ZERO), Proof.Sort(Nat.ZERO))
    verifier.verifyAndRegisterEntry(Sort(Nat.ZERO), Proof.Global(Nat.ZERO))
    val badBody = Proof.Lam(Proof.Sort(Nat.ZERO), Sort(Nat.ZERO), Proof.Var(Nat(1)))
    check(runCatching { verifier.verifyAndRegisterEntry(Pi(Sort(Nat.ZERO), Sort(Nat.ZERO)), badBody) }
        .exceptionOrNull() is IllegalArgumentException)
    check(runCatching {
        verifier.withBinder(Sort(Nat.ZERO)) { verifier.verifyAndRegisterEntry(Sort(Nat.ZERO), Proof.Var(Nat.ZERO)) }
    }.exceptionOrNull() is IllegalArgumentException)
    check(verifier.depth == 0 && verifier.statementCount == 2)
} finally {
    System.setIn(stdin)
}


// A well-framed XPR5 entry may still fail typing: decode U₀ : U₁, then verify it.
val wire = java.util.HexFormat.of().parseHex(
    "585052350001000001000000")
var decoded = 0
DataInputStream(wire.inputStream()).readCertificate { statement, proof ->
    decoded++
    check(statement == Sort(Nat(1)) && proof == Proof.Sort(Nat.ZERO))
    check(runCatching { verifier.verifyAndRegisterEntry(statement, proof) }
        .exceptionOrNull() is IllegalArgumentException)
}
check(decoded == 1 && verifier.statementCount == 2)

// Keep all 63 magnitude bits of an index until the verifier checks its scope.
val wideIndex = java.util.HexFormat.of().parseHex(
    "585052350001018123456789abcdef000000")
DataInputStream(wideIndex.inputStream()).readCertificate { statement, _ ->
    check(statement == Var(Nat(0x0123456789abcdefL)))
}

// Whitespace and high bytes remain data, including at the certificate boundary.
val binaryRank = java.util.HexFormat.of().parseHex("58505235000100800000000a0d20ff000000")
DataInputStream(binaryRank.inputStream()).readCertificate { term, _ ->
    check(term == Sort(Nat(0x0a0d20ff)))
}
for (suffix in listOf(0x09, 0x0a, 0x0d, 0x20, 0x85, 0xff)) {
    val input = DataInputStream((wire + suffix.toByte()).inputStream())
    check(runCatching { input.readCertificate { _, _ -> } }.exceptionOrNull() is IllegalArgumentException)
}

// The term companion reads exactly one tree, leaving the following field available.
val successive = java.util.HexFormat.of().parseHex("02010001050002ff")
val input = DataInputStream(successive.inputStream())
check(Term.read(input) == App(Var(Nat(1)), Global(Nat(2))))
check(input.readUnsignedByte() == 255)

// Read two unframed paths and a recursive proof consecutively from one stream.
val readerBytes = java.util.HexFormat.of().parseHex(
    "0000" + "000002" +                             // empty path starting at U₂
    "0002" + "000000" + "0003" + "000001" + "0004" + "000002" +
    "07" + "0003" + "01" + "0002" + "ff")           // Use(3, Var(2)), sentinel
DataInputStream(readerBytes.inputStream()).use { s ->
    val empty = Path.read(s)
    check(empty.steps.isEmpty() && empty.end == Sort(Nat(2)))
    val path = Path.read(s)
    check(path == Path(Sort(Nat.ZERO), listOf(Step(Nat(3), Sort(Nat(1))), Step(Nat(4), Sort(Nat(2))))))
    check(path.end == Sort(Nat(2)))
    check(Proof.read(s) == Proof.Use(Nat(3), Proof.Var(Nat(2))))
    check(s.readUnsignedByte() == 255)
}

// A count of 2³² still requires a first step. Only the starting term is present.
val missingSteps = java.util.HexFormat.of().parseHex("8000000100000000" + "000000")
DataInputStream(missingSteps.inputStream()).use { s ->
    check(runCatching { Path.read(s) }.exceptionOrNull() is java.io.EOFException)
}

check(Term.TAGS.entries.map { it.name } == listOf("Sort","Var","App","Lam","Pi","Global"))
check(Proof.TAGS.entries.map { it.name } == listOf("Sort","Var","App","Lam","Pi","Global","Cast","Use"))
