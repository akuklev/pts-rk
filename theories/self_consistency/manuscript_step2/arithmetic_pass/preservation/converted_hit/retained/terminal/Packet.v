(** Eight bounded old-table fields: key, depth, two contexts, subject,
    classifier, grade, and the physical constructor tail. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTypedVariable ArithmeticDiscreteOrder
 ArithmeticFusedPathClosure ArithmeticPairDeductions ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticSuccessorDeductions ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import GradeInduction.
From ManuscriptRetainedTerminal Require Path.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation sb := subst_term.
Definition risk k tail := Or (Eq k(unary CApplication tail))(Eq k(unary CConversion tail)).
Definition witness V H c (v:env) :=
 And (typed V H (v 1)(v 2)(v 3)(v 0)(v 4)(v 5)(v 6))
 (And (risk(v 0)(v 7)) (And (Le(v 0)c) (Path.path V c(v 0)))).
Definition result V H c := locals 8 V (witness (Var 8)(Var 9)(Var 10) Var) [V;H;c] (fun _=>Zero).
Lemma risk_sub k t f:subst_formula f(risk k t)=risk(sb f k)(sb f t).
Proof. unfold risk;cbn [subst_formula];rewrite !ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma witness_sub V H c v f:subst_formula f(witness V H c v)=witness(sb f V)(sb f H)(sb f c)(mapped(sb f)v).
Proof. unfold witness,typed;cbn [subst_formula];rewrite fact_subst,risk_sub,Path.path_sub;reflexivity. Qed.
Lemma result_sub V H c f:subst_formula f(result V H c)=result(sb f V)(sb f H)(sb f c).
Proof. unfold result;rewrite locals_sub;reflexivity. Qed.
Lemma result_ren V H c f:rename_formula f(result V H c)=result(rn f V)(rn f H)(rn f c).
Proof. unfold result;rewrite locals_ren;reflexivity. Qed.
Lemma small V H c:bounded(result V H c).
Proof. apply locals_bounded,bounded_and;[apply fact_bounded|apply bounded_and;[apply bounded_or;apply bounded_eq|apply bounded_and;[apply bounded_le|apply Path.small]]]. Qed.
Lemma put G V H c v (fits:forall i,i<8->derives G(Le(v i)V))
 (data:derives G(witness V H c v)):derives G(result V H c).
Proof. apply(RoundLogic.introduce G 8 V (witness (Var 8)(Var 9)(Var 10) Var) [V;H;c] (fun _=>Zero) v fits);unfold RoundLogic.call;rewrite witness_sub;exact data. Qed.
Lemma read G V H c Z (row:derives G(result V H c))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall v, (forall i,i<8->derives J(Le(v i)(rn f V)))->
  derives J(witness(rn f V)(rn f H)(rn f c)v)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate G 8 V (witness (Var 8)(Var 9)(Var 10) Var) [V;H;c] (fun _=>Zero) Z row);intros J f m v fits data;unfold RoundLogic.call in data;rewrite witness_sub in data;exact(use J f m v fits data). Qed.
Lemma prepend G V H c k (strict:derives G(Le(Succ k)c))(edge:derives G(Path.path V c k))
 (child:derives G(result V H k)):derives G(result V H c).
Proof.
 eapply(read _ _ _ _ _ child);intros J f m v fits data;rewrite result_ren.
 pose proof(m _ edge)as step;rewrite Path.path_ren in step.
 pose(first:=and_left _ _ _ data);pose(rest:=and_right _ _ _ data).
 pose(last:=and_right _ _ _ rest).
 pose(decrease:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _(and_left _ _ _ last))(m _ strict)).
 apply(put _ _ _ _ v fits);apply(and_intro _ _ _ first);apply(and_intro _ _ _ (and_left _ _ _ rest)).
 exact(and_intro _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ decrease)
   (ArithmeticFusedPathClosure.compose _ _ _ _ _ _ step(and_right _ _ _ last))).
Qed.
Print Assumptions small.
Print Assumptions read.
Print Assumptions prepend.
