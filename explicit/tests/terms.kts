import java.io.DataInputStream
import ptsrk.explicit.cli.Nat
import ptsrk.explicit.typechecker.*
import ptsrk.explicit.typechecker.Term.*
import ptsrk.explicit.typechecker.matchesAfterWeakening
import ptsrk.explicit.elaborator.substitute

// A small shared tree can have an unfolded volume greater than a machine word.
val maxWord = Nat(Long.MAX_VALUE)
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
    verifier.verifyAndRegisterEntry(universe, Proof.Sort(Nat.ZERO))
    verifier.verifyAndRegisterEntry(universe, Proof.Global(Nat.ZERO))
    val badBody = Proof.Lam(Proof.Sort(Nat.ZERO), universe, Proof.Var(Nat(1)))
    check(runCatching { verifier.verifyAndRegisterEntry(Pi(universe, universe), badBody) }
        .exceptionOrNull() is IllegalArgumentException)
    check(runCatching {
        verifier.withBinder(universe) { verifier.verifyAndRegisterEntry(universe, Proof.Var(Nat.ZERO)) }
    }.exceptionOrNull() is IllegalArgumentException)
    check(verifier.depth == 0 && verifier.statementCount == 2)
} finally {
    System.setIn(stdin)
}


// A well-framed XPR4 entry may still fail typing: decode U₀ : U₁, then verify it.
val wire = java.util.HexFormat.of().parseHex(
    "5850523400000001000000000000000001000000000000000000")
var decoded = 0
DataInputStream(wire.inputStream()).readCertificate { statement, proof ->
    decoded++
    check(statement == Sort(Nat(1)) && proof == Proof.Sort(Nat.ZERO))
    check(runCatching { verifier.verifyAndRegisterEntry(statement, proof) }
        .exceptionOrNull() is IllegalArgumentException)
}
check(decoded == 1 && verifier.statementCount == 2)

// A four-byte index retains its unsigned value before the verifier checks scope.
val wideIndex = java.util.HexFormat.of().parseHex(
    "585052340000000101ffffffff000000000000000000")
DataInputStream(wideIndex.inputStream()).readCertificate { statement, _ ->
    check(statement == Var(Nat(0xffffffffL)))
}

// Whitespace and high bytes remain data, including at the certificate boundary.
val binaryRank = wire.clone().also {
    it[13] = 0x0a
    it[14] = 0x0d
    it[15] = 0x20
    it[16] = 0xff.toByte()
}
DataInputStream(binaryRank.inputStream()).readCertificate { term, _ ->
    check(term == Sort(Nat(0x0a0d20ff)))
}
for (suffix in listOf(0x09, 0x0a, 0x0d, 0x20, 0x85, 0xff)) {
    val input = DataInputStream((wire + suffix.toByte()).inputStream())
    check(runCatching { input.readCertificate { _, _ -> } }.exceptionOrNull() is IllegalArgumentException)
}

// The term companion reads exactly one tree, leaving the following field available.
val successive = java.util.HexFormat.of().parseHex("0201000000010500000002ff")
val input = DataInputStream(successive.inputStream())
check(Term.read(input) == App(Var(Nat(1)), Global(Nat(2))))
check(input.readUnsignedByte() == 255)

check(Term.TAGS.entries.map { it.name } == listOf("Sort","Var","App","Lam","Pi","Global"))
check(Proof.TAGS.entries.map { it.name } == listOf("Sort","Var","App","Lam","Pi","Global","Cast","Use"))
