(** The family selected from the operator fits the input height. Its paired
    generation packet names both this family and the prescribed body key. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptPricedGeneration Require Result State.
From ManuscriptPricedOneConversion Require Pinned.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition result e a U H K h k:=BEx(Double.ceiling h)
 (Pinned.packet(act S e)(act S a)(sh U)(sh H)(sh K)(sh h)(sh(State.bill h))(Var 0)(sh k)).
Lemma ren e a U H K h k f:rename_formula f(result e a U H K h k)=
 result(act f e)(act f a)(rn f U)(rn f H)(rn f K)(rn f h)(rn f k).
Proof.
 unfold result,BEx;cbn [rename_formula];rewrite Pinned.packet_ren.
 unfold Pinned.packet,Pinned.args,Result.args,mapped.
 rewrite !ArithmeticFormulaActions.rename_shift,State.bill_ren;reflexivity.
Qed.
Lemma put G e a U H K h B k (bound:derives G(Le B(Double.ceiling h)))
 (packet:derives G(Pinned.packet e a U H K h(State.bill h)B k)):derives G(result e a U H K h k).
Proof.
 apply(ex_intro _ _ B);unfold inst,result,Pinned.packet,Pinned.args,Result.args,mapped,BEx;
 cbn [subst_formula];rewrite locals_sub;cbn [map List.app subst_term replace_zero];
 rewrite !ArithmeticEquality.instantiate_shift_term;exact(and_intro _ _ _ bound packet).
Qed.
Theorem read G e a U H K h k Z (has:derives G(result e a U H K h k))
 (use:forall J f,TypingViews.moves G J f->forall B,derives J(Le B(Double.ceiling(rn f h)))->
  derives J(Pinned.packet(act f e)(act f a)(rn f U)(rn f H)(rn f K)(rn f h)(State.bill(rn f h))B(rn f k))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact has|].
 match goal with |-derives (?A :: ?I) _=>pose(row:=here I A)end.
 apply(use _ S(ArithmeticSourceModelWitnesses.under_binder _ _)(Var 0)(and_left _ _ _ row)).
 rewrite <-State.bill_ren;exact(and_right _ _ _ row).
Qed.
Print Assumptions put.
Print Assumptions read.
