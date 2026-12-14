(** A fixed receiver can discharge the binder callback using an actual raw
    Shift and the new six-rule Code. The old erased scope supplies the new
    scope at the same original width. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticShiftScope ArithmeticCallSyntax ArithmeticModelCarrier.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import RawWrites Donor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Theorem from_rows G D e n k w u' y
 (size:derives G(Le y(e 6)))(scope:derives G(scoped(e 22)(e 23)(Succ n)y))
 (shift:derives G(shifted(e 14)(e 15)w y))(code:derives G(erases(e 12)(e 13)(Succ n)u' y))
 (next_source:derives G(provenance D e(Succ n)(Succ k)u' y)):
 derives G(next D e n k w u').
Proof. apply(put _ _ _ _ _ _ _ y shift);exact(and_intro _ _ _ size(and_intro _ _ _ scope(and_intro _ _ _ code next_source))). Qed.

Theorem from_seed_shift G D e n k u w u' y
 (seed:derives G(model(e 22)(e 23)(Succ(e 22))))(base:derives G(model(e 14)(e 15)(Succ(e 14))))
 (inc:derives G(Le(e 22)(e 14)))(price:derives G(Le(Workspace.price(e 6))(e 22)))
 (depth:derives G(Le n(e 6)))(size:derives G(Le y(e 6)))(old:derives G(live D e n k u w))
 (shift:derives G(shifted(e 22)(e 23)w y))(code:derives G(erases(e 12)(e 13)(Succ n)u' y))
 (next_source:derives G(provenance D e(Succ n)(Succ k)u' y)):
 derives G(next D e n k w u').
Proof.
 pose(p:=fun j=>nth j[n;y]Zero).
 assert(regs:Workspace.small G p(e 6))by(intros [|[|j]];cbn[p nth];[exact depth|exact size|destruct j;apply zero]).
 pose proof(Workspace.pay G(invoke Scope[Succ(Var 0);Var 1])p (e 6)ltac:(vm_compute;lia)regs)as addr.
 rewrite ArithmeticCallSyntax.invoke_subst in addr.
 pose(scope:=ArithmeticShiftScope.scope_shift G (e 22)(e 23)n Zero w y seed (and_left _ _ _(and_right _ _ _ old))
   shift (transitive _ _ _ _ addr price)).
 exact(from_rows _ _ _ _ _ _ _ _ size scope (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc seed base shift)code next_source).
Qed.
Print Assumptions from_seed_shift.
