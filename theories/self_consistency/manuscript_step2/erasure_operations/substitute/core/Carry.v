(** Enter a binder with the actual shifted full operand from its substitution
    row. Allocate the next pair of tables and construct the corresponding
    erased operand and Code there. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticModelCarrier
 ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticFiniteSetActions.
From ManuscriptArithmeticPass Require Import TowerSampling.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureShift Require Allocated Carrier.
From ManuscriptErasureSubstitute Require Import RawWrites CarryState.
From ManuscriptErasureSubstitute Require OperandDonor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.

Lemma shifted_ren W R u v f:rename_formula f(shifted W R u v)=shifted(rn f W)(rn f R)(rn f u)(rn f v).
Proof. unfold shifted,original;rewrite fact_rename;reflexivity. Qed.

Definition read G U P T L n t' y F (input:derives G(Allocated.written U P T L n Zero t' y))
 (use:forall J f v, moves G J f -> derives J(shifted(rn f U)(rn f P)(rn f y)v) ->
   derives J(erases(rn f T)(rn f L)(Succ(rn f n))(rn f t')v) -> derives J(rename_formula f F)):derives G F.
Proof. eapply ex_elim;[exact input|]. apply(use _ S (Var 0));[intros A a;apply under,renaming,a|
 eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here]. Qed.

Definition advance G z F n k u w u' b r h b' r' h' Z
 (old:derives G(state z F n k u w b r h)) (upper:derives G(Le b'(maximum z)))
 (digit:derives G(selected OperandDonor.stride z(Succ k)b'))
 (budget:derives G(Le(ArithmeticTermTowerBounds.iterate OperandDonor.stride b)b'))
 (dest:derives G(model b' r'(Succ b')))(six':derives G(TypingProgram.model b' r'(Succ b')h'))
 (link:derives G(shifted b r u u'))
 (use:forall J f w',moves G J f -> derives J(shifted(rn f b')(rn f r')(rn f w)w') ->
   derives J(state(map_window(rn f)z)(rn f F)(Succ(rn f n))(Succ(rn f k))(rn f u')w'(rn f b')(rn f r')(rn f h')) ->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(cost:=transitive _ _ _ _ (and_left _ _ _(Carrier.heights G b))budget).
 pose(root:=Allocated.at_receiver G b h b r b b' r' b' h' n Zero u w u' (reflexive _ _)(reflexive _ _)
  cost cost (CarryState.raw _ _ _ _ _ _ _ _ _ _ old)(CarryState.six _ _ _ _ _ _ _ _ _ _ old)dest six'
  (zero _ _)(CarryState.operand _ _ _ _ _ _ _ _ _ _ old)link).
 pose(inc:=transitive _ _ _ _ (CarryState.include_raw _ _ _ _ _ _ _ _ _ _ old)
    (transitive _ _ _ _(ArithmeticTermTowerBounds.increasing OperandDonor.stride G b)budget)).
 eapply(read _ _ _ _ _ _ _ _ _ root);intros J f v mv shift row.
 apply(use _ _ _ mv shift);unfold state.
 apply and_intro;[|apply and_intro;[|apply and_intro;[|apply and_intro;[|apply and_intro]]]].
 - pose proof(mv _ digit)as d;rewrite selected_ren in d;exact d.
 - exact(mv _ upper).
 - exact(mv _ inc).
 - pose proof(mv _ dest)as d;rewrite model_rename in d;exact d.
 - pose proof(mv _ six')as d;rewrite model_ren in d;exact d.
 - exact row.
Qed.
Print Assumptions advance.
