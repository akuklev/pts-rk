(** Seed the fixed substitution callback at the original operand. The full
    operand's bound is read from the input Substitute row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAdditionOrder.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Payment.
From ManuscriptErasureScope Require Scope.
From ManuscriptErasureShift Require DigitRoom.
From ManuscriptErasureSubstitute Require Donor Frame RawWrites.
From ManuscriptErasureLifting Require Compact.
From ManuscriptErasureLiftingClient Require Provider.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Theorem from_operand G e n k u y (m:derives G(Provider.resources e))(ub:derives G(Le u(e 3)))
 (c:derives G(erases(e 1)(e 2)n u y)):
 derives G(ManuscriptErasureSubstitute.Donor.live Provider.provenance e n k u y).
Proof.
 pose(f:=and_left _ _ _ m);pose(extra:=and_right _ _ _ m).
 pose(seed:=ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.seed_raw f).
 pose(fit:=ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.source_fit f).
 pose(inc:=ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.max_seed f).
 pose(price:=ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.seed_price f).
 pose(raw:=ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.source_raw f).
 pose(six:=ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.source_six f).
 pose(fee:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ fit)price).
 assert(digits:derives G(Le(ManuscriptArithmeticEquations.AgreementScope.scope_width 5)(e 22))).
 { eapply transitive;[apply(DigitRoom.room G (e 6))|].
   eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 7 256);lia|exact price]. }
 pose(sc:=Scope.scope G(e 1)(e 2)(e 3)(e 4)(e 22)(e 23)six raw seed
 (transitive _ _ _ _(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.original_fit f)inc)fee digits n u y c).
 pose(rp:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ extra)(transitive _ _ _ _ price(Provider.raw_up _ _ f))).
 pose(tp:=transitive _ _ _ _ rp(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.target_six_width f)).
 pose(env0:=fun i=>nth i[e 1;e 2;e 3;e 4;Provider.bound e;e 20;e 21;e 12;e 13]Zero).
 pose(C:=Compact.same G env0 n u y (and_intro _ _ _ six(and_intro _ _ _ raw
 (and_intro _ _ _(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.target_raw f)
 (and_intro _ _ _(ManuscriptErasureSubstitute.Frame.get _ _ ManuscriptErasureSubstitute.Frame.target_six f)(and_intro _ _ _ rp tp)))))
 (ArithmeticAdditionOrder.monotone _ _ _ _ _ (Payment.within _ _ _ _ _ 0 c)ub)c).
 exact(and_intro _ _ _(transitive _ _ _ _(Payment.within _ _ _ _ _ 2 c)fit)
 (and_intro _ _ _ sc(and_intro _ _ _(and_left _ _ _ C)(eq_reflexivity _ _)))).
Qed.
Theorem from_substitution G e n k u y t x (m:derives G(Provider.resources e))(c:derives G(erases(e 1)(e 2)n u y))
 (s:derives G(RawWrites.sub(e 3)(e 4)k u t x)):
 derives G(ManuscriptErasureSubstitute.Donor.live Provider.provenance e n k u y).
Proof. exact(from_operand _ _ _ _ _ _ m(Payment.within _ _ _ _ _ 1 s)c). Qed.
Print Assumptions from_substitution.
