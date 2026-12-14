(** Recovering the ordinary H-model premise used by the classical cardinal
    algebra has exactly the strength of metatheoretic DNE. Necessity already
    uses only the one-element finite H carrier and equality reflexivity. *)
From Hw Require Import Theories Syntax HSetSemantics HSetoidSemantics.
From AppendixA Require FiniteModel.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardCore RelativeCardBoundary.
Unset Implicit Arguments.
Local Abbreviation one_model := (FiniteModel.model 0).
Definition labelled (P:Prop) : h_setoid_structure :=
  {| hs_carrier:=hs_carrier one_model;
     hs_default:=hs_default one_model; hs_hierarchy:=hs_hierarchy one_model;
     hs_membership:=hs_membership one_model;
     hs_equality:=fun x y=>hs_equality one_model x y /\ P |}.
Lemma labelled_term P t v : hs_term_denote (labelled P) v t = hs_term_denote one_model v t.
Proof. induction t;try reflexivity. destruct n;cbn;congruence. Qed.
Lemma labelled_read B P (credit:RelativeR.J B P) p :
  forall v,RelativeRecovery.interpret B (labelled P) v p <-> RelativeRecovery.interpret B one_model v p.
Proof.
  induction p as [a c|f a|f a c|f a c d|p ih q jh|p ih|p ih];intro v.
  - change (RelativeR.J B (hs_equality one_model (hs_term_denote (labelled P) v a)
       (hs_term_denote (labelled P) v c) /\ P) <->
      RelativeR.J B (hs_equality one_model (hs_term_denote one_model v a)(hs_term_denote one_model v c))).
    rewrite !labelled_term. unfold RelativeR.J in *. firstorder.
  - reflexivity.
  - destruct f;[|reflexivity]. cbn [RelativeRecovery.interpret hs_formula_denote].
    now rewrite !labelled_term.
  - reflexivity.
  - cbn [RelativeRecovery.interpret]. now rewrite ih,jh.
  - cbn [RelativeRecovery.interpret]. now rewrite ih.
  - split;intros all x;apply ih,all.
Qed.
Lemma labelled_laws B P (credit:RelativeR.J B P) : RelativeRecovery.laws B (labelled P).
Proof. intros tag p ax v. apply (proj2 (labelled_read B P credit p v)),(RelativeCardBoundary.laws B 0 tag p ax). Qed.
Lemma labelled_refl P : hs_model (labelled P) -> P.
Proof.
  intro hm. exact (proj2 (hm (LEqRefl (Var 0)) _ eq_refl (fun _=>hs_default one_model))).
Qed.

Lemma ordinary_read (dne:h_classical) M p : forall v,
  RelativeRecovery.interpret False M v p <-> hs_formula_denote M v p.
Proof.
  induction p as [a c|f a|f a c|f a c d|p ih q jh|p ih|p ih];intro v.
  1-4: match goal with |- RelativeRecovery.interpret _ _ _ ?a <-> ?P =>
    change ((~ ~ P) <-> P);split;[apply dne|tauto] end.
  - cbn [RelativeRecovery.interpret hs_formula_denote]. now rewrite ih,jh.
  - cbn [RelativeRecovery.interpret hs_formula_denote]. now rewrite ih.
  - split;intros all x;apply ih,all.
Qed.
Theorem ordinary_recovery_exact :
  (forall M,RelativeRecovery.laws False M -> hs_model M) <-> h_classical.
Proof.
  split.
  - intros recover P nn. apply (labelled_refl P),recover,(labelled_laws False P nn).
  - intros dne M hm tag p ax v. apply (proj1 (ordinary_read dne M p v)),(hm tag p ax).
Qed.
Theorem ordinary_apartness_fails :
 ~ (forall B M anchor, RelativeRecovery.laws B M -> RelativeCardCore.core B M anchor ->
       RelativeR.J False (exists x y, ~ RelativeHLogic.eqv B M x y)).
Proof.
  intro choose. apply (choose True one_model (hs_default one_model) (RelativeCardBoundary.laws True 0)
     (fun _=>I)). intros [x [y separate]]. apply separate. exact (fun _=>I).
Qed.
Print Assumptions ordinary_recovery_exact.
Print Assumptions ordinary_apartness_fails.
