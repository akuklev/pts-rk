(** Construct the original-step word below a carrier determined by the
    term digits and the paid length of the physical forward suffix. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticFixedForwardSyntax ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticFixedForwardInvariant ArithmeticFusedSuffixDigitBound
 ArithmeticNormalOriginal ArithmeticOriginalStepProgram ArithmeticNormalStepProgram ArithmeticNormalizedFacts ArithmeticGreedyWalkSyntax ArithmeticGreedyWalkCombine
 ArithmeticNormalHistorySyntax ArithmeticFusedLocatedWalk ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticOrderDifference ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticParallelPassBudget.
Module ArithmeticFusedSuffixCompression.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation walk:=ArithmeticNormalHistorySyntax.result.
Local Abbreviation cfg:=ArithmeticFixedForwardSyntax.conditions. Local Abbreviation entry:=ArithmeticFixedForwardSyntax.entry.
Local Abbreviation raw:=ArithmeticFixedForwardBudget.raw. Local Abbreviation step:=ArithmeticFixedForwardBudget.step.
Local Abbreviation original:=ArithmeticFixedForwardBudget.original. Local Abbreviation query:=ArithmeticOriginalStepProgram.query.
Local Abbreviation dig:=ArithmeticBoundedDigits.digitF. Local Abbreviation om:=ArithmeticOriginalStepProgram.model.
Local Ltac moved_walk m w:=let d:=fresh in pose proof(m _ w)as d;rewrite ArithmeticNormalHistorySyntax.history_rename,ArithmeticFixedForwardBudget.step_rename in d;exact d.
Local Ltac moved_digit m w:=let d:=fresh in pose proof(m _ w)as d;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in d;cbn [rename_term] in d;rewrite ArithmeticFixedForwardBudget.step_rename in d;exact d.

Lemma at_index G f t z l L i y (V:=step(f 0)(f 1)(f 2))
 (conf:derives G(cfg f))(start:derives G(entry f Zero t))(len:derives G(Le l(f 1)))
 (word:derives G(hist V(f 11)(f 13)t z l L))(idx:derives G(Le i l))(digit:derives G(dig L(Succ V)i y)):
 derives G(Le y(raw(f 0)(f 1))).
Proof.
 eapply ex_elim;[exact(ArithmeticOrderDifference.total G i l idx)|].
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(eq:=and_right _ _ _ (here C A))end.
 unfold shift_formula;cbn [rename_formula];rewrite ArithmeticFixedForwardBudget.raw_rename.
 eapply(ArithmeticFusedSuffixDigitBound.at_elapsed _ (ren S f)(rn S t)(rn S z)(rn S l)(rn S L)(rn S i)(Var 0)(rn S y));
 [lift m conf ArithmeticFixedForwardSyntax.conditions_rename|lift m start ArithmeticFixedForwardSyntax.entry_rename|exact(m _ len)|
 unfold V in word;moved_walk m word|apply symmetry;exact eq|unfold V in digit;moved_digit m digit].
Qed.

Definition carrier b age:=let a:=raw b age in Add age(Add a(query a a a)).
Lemma carrier_ren b age f:rn f(carrier b age)=carrier(rn f b)(rn f age).
Proof. unfold carrier;cbn [rename_term];rewrite ArithmeticOriginalStepProgram.query_rename,ArithmeticFixedForwardBudget.raw_rename;reflexivity. Qed.
Lemma query_bound G b n x y (N:derives G(Le n b))(X:derives G(Le x b))(Y:derives G(Le y b)):
 derives G(Le(query n x y)(query b b b)).
Proof.
 pose(u:=fun i:nat=>match i with 0=>n|1=>x|_=>y end).
 pose proof(ArithmeticParallelPassBudget.expression_monotone(query(Var 0)(Var 1)(Var 2))G u (fun _=>b) ltac:(intros [|[|i]];[exact N|exact X|exact Y]))as h.
 rewrite !ArithmeticOriginalStepProgram.query_subst in h;exact h.
Qed.
Local Opaque raw step original.
Theorem compress G f t z l L O (V:=step(f 0)(f 1)(f 2))(U:=carrier(f 0)(f 1))
 (conf:derives G(cfg f))(start:derives G(entry f Zero t))(len:derives G(Le l(f 1)))
 (word:derives G(hist V(f 11)(f 13)t z l L))(mo:derives G(om U(f 7)(Succ(original(f 0)(f 1)(f 2)))O)):
 derives G(walk U O(f 13)t z l).
Proof.
 pose(p:=ArithmeticGreedyWalkCombine.values V(f 11)(f 13)t z l L U O(f 13)Zero z Zero).
 pose(charts:=and_left _ _ _ conf).
 pose(mn:=ArithmeticFixedForwardModels.normal_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ charts).
 pose(mq:=ArithmeticFixedForwardModels.step_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ charts).
 eapply(ArithmeticGreedyWalkCombine.enlarge G U O(f 13)t z(Add Zero l));[eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive]|].
 eapply(ArithmeticFusedLocatedWalk.traced G p);constructor.
 - intros K g move i x y I X Y E.
   pose(ff:=ren g f).
   assert(cf:derives K(cfg ff)) by (lift move conf ArithmeticFixedForwardSyntax.conditions_rename).
   assert(st:derives K(entry ff Zero(rn g t))) by (lift move start ArithmeticFixedForwardSyntax.entry_rename).
   assert(w:derives K(hist(step(ff 0)(ff 1)(ff 2))(ff 11)(ff 13)(rn g t)(rn g z)(rn g l)(rn g L))) by (unfold V in word;moved_walk move word).
   pose(len0:=move _ len).
   change(derives K(dig(rn g L)(Succ(rn g V))(Succ i)x))in X.
   change(derives K(dig(rn g L)(Succ(rn g V))i y))in Y.
   unfold V in X,Y;rewrite ArithmeticFixedForwardBudget.step_rename in X,Y.
   pose(xb:=at_index K ff _ _ _ _ (Succ i)x cf st len0 w I X).
   pose(yb:=at_index K ff _ _ _ _ i y cf st len0 w (ArithmeticCallBounds.forget_successor _ _ _ I) Y).
   pose(nb:=transitive K _ _ _ (ArithmeticFixedForwardInvariant.context_bound K ff cf)(ArithmeticFixedForwardBudget.seed_raw K(ff 0)(ff 1))).
   eapply(ArithmeticNormalOriginal.translate K (rn g V)(rn g(f 7))(rn g(Succ(original(f 0)(f 1)(f 2))))(rn g(f 8))(rn g V)(rn g(f 11))(rn g U)(rn g O)(rn g(f 13))x y).
   + lift move mn ArithmeticNormalizedFacts.model_rename.
   + lift move mq ArithmeticNormalStepProgram.model_rename.
   + lift move mo ArithmeticOriginalStepProgram.model_rename.
   + exact E.
   + unfold U;rewrite carrier_ren;unfold carrier;eapply transitive;[apply(query_bound _ _ _ _ _ nb xb yb)|].
     do 2 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply reflexive.
 - exact word.
 - pose(zb:=at_index G f t z l L Zero z conf start len word (zero G l)(ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ word)).
   unfold p,ArithmeticGreedyWalkCombine.values,U,carrier;eapply transitive;[exact zb|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|].
   eapply transitive;[exact len|unfold p,ArithmeticGreedyWalkCombine.values,U,carrier;apply ArithmeticAdditionCancellation.extend_right].
 - apply eq_reflexivity.
Qed.
End ArithmeticFusedSuffixCompression.
Print Assumptions ArithmeticFusedSuffixCompression.compress.
