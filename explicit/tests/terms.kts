import ptsrk.explicit.cli.Nat
import ptsrk.explicit.typechecker.Term
import ptsrk.explicit.typechecker.Term.*
import ptsrk.explicit.typechecker.lifted
import ptsrk.explicit.typechecker.zero
import ptsrk.explicit.elaborator.substitute

// A small shared tree can have an unfolded volume greater than a machine word.
val maxWord = Nat(Long.MAX_VALUE)
var tree: Term = Sort(zero)
repeat(63) { tree = App(tree, tree) }
check(tree.volume == maxWord + maxWord + 1)
check(tree.volume - maxWord - 1 == maxWord)
check(runCatching { tree.volume.toLong() }.exceptionOrNull() is IllegalArgumentException)

// The lambda domain is outside its binder. Substitution lifts the free
// argument only in the body and keeps the bound occurrence at index zero.
val body = Lam(Var(zero), App(Var(Nat(1)), Var(zero)))
val result = body.substitute(Var(Nat(2)))
check(result == Lam(Var(Nat(2)), App(Var(Nat(3)), Var(zero))))
check(!lifted(Global(zero), Var(zero), zero, zero))
