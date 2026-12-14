(** Bounded object induction on the diagram index. The local successor
    construction may reuse actual fixed rows in the surrounding context. *)
From PTSrk.SelfConsistency Require Import ArithmeticFiniteChoiceConstruction ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticInductionSyntax
 ArithmeticBoundedDigitSubstitution ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Export RoundChain RoundLogic RoundPath.
From Pi1Limits Require Export FixedDegreeEmitGrowth.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation call:=RoundLogic.call. Local Abbreviation st:=subst_term.
Definition step_rule (F:list formula->env->Type) E L:=forall G (e:env) i x Z,
 F G e->derives G(Le(Succ i)(e 0))->derives G(call L[i;x]e)->
 (forall J f,mv G J f->forall y,derives J(Le y(rn f(e 1)))->derives J(call E[rn f i;rn f x;y](mapped(rn f)e))->
 derives J(call L[Succ(rn f i);y](mapped(rn f)e))->derives J(rename_formula f Z))->derives G Z.
Definition carry (F:list formula->env->Type):=forall G J f, mv G J f->forall e,F G e->F J(mapped(rn f)e).
Lemma step G F E L i e (move:carry F)(go:step_rule F E L)(F0:F G e)(I:derives G(Le(Succ i)(e 0)))
 (P:derives G(state E L i e)):derives G(state E L(Succ i)e).
Proof.
 eapply(read_state _ _ _ _ _ _ P);intros J f m T x Q;rewrite state_ren.
 pose proof(move _ _ _ m _ F0)as fr.
 eapply(go _ (mapped(rn f)e)(rn f i)x _ fr (m _ I) (and_right _ _ _ (and_right _ _ _ Q))).
 intros K g v y B row live;rewrite state_ren.
 pose proof(v _ (and_left _ _ _ Q))as X.
 pose proof(v _ (and_left _ _ _ (and_right _ _ _ Q)))as H;unfold intact in H;cbn [rename_formula] in H;
 rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,rows_ren in H.
 eapply write_state;[exact B|eapply advance;[exact H|exact X|exact B|exact row]|exact live].
Qed.
Lemma run G F E L e (BE:bounded E)(BL:bounded L)(move:carry F)(go:step_rule F E L)(fr:F G e)
 (B:derives G(Le(e 2)(e 1)))(origin:derives G(call L[Zero;e 2]e)):derives G(state E L(e 0)e).
Proof.
 assert(A:derives G(All(point E L e))).
 { apply induct.
   - apply bounded_imp;[constructor|apply state_small;assumption].
   - rewrite point_inst;apply imp_intro,under;apply start;assumption.
   - apply all_intro,imp_intro,imp_intro.
     unfold point at 1;cbn [subst_formula];rewrite state_sub.
     rewrite (state_ext E L _ (mapped (st next_subst)(mapped shift_term e)) (mapped shift_term e)) by (intro;apply ArithmeticOrderDeductions.next_shift).
     match goal with |-derives ?J _ => assert(F0:F J (mapped shift_term e)) end.
     { eapply move;[|exact fr]. intros A0 p;do 2 apply under;apply renaming,p. }
     eapply(step _ F _ _ (Var 0)(mapped shift_term e) move go);[exact F0| |].
     + eapply ArithmeticFiniteChoiceConstruction.same_formula;[apply here|].
       cbn [subst_term next_subst];rewrite ArithmeticOrderDeductions.next_shift;reflexivity.
     + eapply imp_elim;[apply under,here|]. eapply ArithmeticCallBounds.forget_successor.
       eapply ArithmeticFiniteChoiceConstruction.same_formula;[apply here|].
       cbn [subst_term next_subst];rewrite ArithmeticOrderDeductions.next_shift;reflexivity. }
 pose proof(all_elim _ _ (e 0) A)as R;rewrite point_inst in R;eapply imp_elim;[exact R|apply reflexive].
Qed.

Print Assumptions run.
