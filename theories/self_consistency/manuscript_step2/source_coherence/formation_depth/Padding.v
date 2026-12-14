(** Arbitrary supplied formation cannot be charged to an unrelated fixed
    source proof. Each conversion is an actual original constructor. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From ManuscriptSourceDecoration Require Import SourceCut.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ExplicitRuleCodes ExplicitProofChecker ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticCheckerFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation U:=(@Syntax.𝓤 nat 0 0).
Definition base:=E.typ_sort ε 0 E.wf_empty.
Definition loop:=E.equal_reflexive _ _ _ base.
Fixpoint formation n:E.typ ε U U:=match n with 0=>base|S i=>E.typ_conversion _ _ _ _ 0 (formation i)loop end.
Definition written n:=literal(ExplicitProofChecker.quote_typing(formation n)).
Lemma literal_ren c f:rename_term f(literal c)=literal c.
Proof. induction c;cbn[literal];[apply ArithmeticCallSyntax.numeral_rename|rewrite ArithmeticCallSyntax.pair_rename,IHc1,IHc2;reflexivity]. Qed.
Lemma unshift G V H n k (T:derives G(Depth.tree V H(shift_term(written n))k)):
 derives G(Depth.tree V H(written n)k).
Proof. unfold shift_term,written in T;rewrite literal_ren in T;exact T. Qed.
Theorem lower n:forall G V H h,derives G(Depth.model V H)->derives G(Depth.tree V H(written n)h)->
 derives G(Le(numeral n)h).
Proof.
 induction n as [|n ih];intros G V H h M T;[apply zero|].
 let j:=constr:(literal(ExplicitRuleCodes.encode_judgment(ExplicitRuleCodes.conclusion(ExplicitRuleCodes.RConversion ε U U U 0)))) in
 let r:=constr:(literal(ExplicitRuleCodes.encode_instance(ExplicitRuleCodes.RConversion ε U U U 0))) in
 let ps:=constr:([written n;literal(ExplicitProofChecker.quote_equality loop)])in
 pose proof(DepthView.forest_of_node _ _ _ j r (codes ps) h M T)as forest;
 pose proof(DepthView.child _ _ _ ps 0 (written n) h eq_refl M forest)as below.
 eapply ex_elim;[exact below|].
 match goal with |-derives (?A::?J) _=>pose proof(and_right _ _ _ (here J A))as z end.
 unfold shift_formula;cbn[rename_formula];rewrite ArithmeticCallSyntax.numeral_rename.
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;eapply (ih _ (shift_term V)(shift_term H)(Var 0))|].
 - match goal with |- derives ?J _=>assert(mv:mv G J S)by(intros A d;apply under,renaming,d) end;pose proof(mv _ M)as m;rewrite Depth.model_ren in m;exact m.
 - apply unshift;exact(and_right _ _ _ z).
 - eapply and_left;exact z.
Qed.
Print Assumptions lower.
