(** Check two already computed erasures against one physical shift. The large
    comparison models are existential auxiliaries of the EA deduction. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticShiftFunctionality ArithmeticEquality ArithmeticCallArguments ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticDigitBounds ArithmeticAdditionCancellation.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews ErasureFunction.
From AgreementIntegration Require AgreementRebase.
From ManuscriptErasureShift Require Allocated Carrier.
From ManuscriptErasureSubstitute Require Import RawWrites Carry OperandDonor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.

Lemma compare_at G W R V H U T L n u w u' y z
 (raw:derives G(model W R(Succ W)))(src:derives G(TypingProgram.model V R(Succ W)H))
 (dest:derives G(model U T(Succ U)))(joint:derives G(TypingProgram.model U T(Succ U)L))
 (v:derives G(Le V U))(r:derives G(Le W U))(room:derives G(Le(Carrier.receiver(Add V W))U))
 (old:derives G(erases V H n u w))(link:derives G(shifted W R u u'))
 (new:derives G(erases V H(Succ n)u' y))(candidate:derives G(shifted W R w z)):
 derives G(Eq z y).
Proof.
 pose(comp:=Allocated.at_receiver G V H W R(Add V W)U T U L n Zero u w u'
   (ArithmeticAdditionCancellation.extend_right _ _ _)(ArithmeticDigitBounds.extend_left _ _ _)room room raw src dest joint(zero _ _)old link).
 pose(claim:=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ raw dest r src joint v new).
 pose(small:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ r raw dest candidate).
 eapply(Carry.read _ _ _ _ _ _ _ _ _ comp);intros J f x mv sx cx.
 pose proof(mv _ dest)as md;rewrite model_rename in md.
 pose proof(mv _ joint)as six;rewrite model_ren in six.
 pose proof(mv _ small)as sm;change(derives J(rename_formula f(shifted U T w z)))in sm;rewrite Carry.shifted_ren in sm.
 pose proof(mv _ claim)as c;change(derives J(rename_formula f(erases U L(Succ n)u' y)))in c;rewrite erases_ren in c.
 eapply ArithmeticEquality.transitivity;[exact(ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ md sm sx)|
 exact(ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ six md cx c)].
Qed.

Theorem compare G W R V H n u w u' y z
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (old:derives G(erases V H n u w))(link:derives G(shifted W R u u'))
 (new:derives G(erases V H(Succ n)u' y))(candidate:derives G(shifted W R w z)):
 derives G(Eq z y).
Proof.
 pose(B:=ArithmeticTermTowerBounds.iterate 832(Add V W)).
 eapply(OperandDonor.models G B);intros J f T L mv _ _ dest joint.
 unfold B in dest,joint;rewrite ArithmeticTermTowerBounds.iterate_rename in dest,joint;cbn[rename_term]in dest,joint.
 pose proof(mv _ raw)as r;rewrite model_rename in r.
 pose proof(mv _ six)as s;rewrite model_ren in s.
 pose proof(mv _ old)as o;pose proof(mv _ new)as p;rewrite erases_ren in o,p.
 pose proof(mv _ link)as full;pose proof(mv _ candidate)as c;rewrite Carry.shifted_ren in full,c.
 eapply(compare_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ r s dest joint);[| | |exact o|exact full|exact p|exact c].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticTermTowerBounds.increasing].
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticTermTowerBounds.increasing].
 - exact(and_left _ _ _(Carrier.heights _ _)).
Qed.
Print Assumptions compare.
