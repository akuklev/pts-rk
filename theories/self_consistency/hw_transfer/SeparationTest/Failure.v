(** Negative readback on the very tuple that passes the ten-field guard. *)
From Stdlib Require Import Lists.List PArith.PArith Lia.
From Fragments Require CodedFragments.
From Hw Require HSetoidSemantics.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax
 DirectRFunctionalCountermodel.
From Uniform Require Import Language GroundLogic.
From TableHierarchy Require Language.
From SelectedModel Require Certificate.
From SeparationTest Require Source Ordinal OrdinalRows Admission Negative.
Import ListNotations FirstOrder FunctionalSyntax.

Theorem negative k (room:2<=k) :
 rejects (OrdinalRows.env k) (TableHierarchy.Language.sentence Source.claim).
Proof. apply Negative.at_rows;[exact room|apply OrdinalRows.member]. Qed.
Theorem checked_and_rejected k (room:2<=k) :
 proves (OrdinalRows.tuple k) Certificate.check /\
 rejects (OrdinalRows.env k) (TableHierarchy.Language.sentence Source.claim).
Proof. split;[apply Admission.checked|now apply negative]. Qed.

Definition instance k : formula 0 :=
 implication (fm(names(OrdinalRows.tuple k))Certificate.check)
             (fm(names(OrdinalRows.env k))(TableHierarchy.Language.sentence Source.claim)).
Theorem counterexample k (room:2<=k) : derives [] (neg (instance k)).
Proof.
 apply implication_intro. eapply implication_elim;[exact(negative k room 0 _)|].
 eapply implication_elim;[apply hypothesis;now left|exact(Admission.checked k 0 _)].
Qed.
Theorem underivable k (room:2<=k) : ~ derives [] (instance k).
Proof.
 intro alleged.
 pose (bad:=implication_elim 0 [] _ falsity (counterexample k room) alleged).
 exact (FunctionalCountermodel.soundness [] falsity bad (fun i=>match i with end)
    (fun p h=>False_rect _ h)).
Qed.
(** The original effective presentation enumerates the axiom line itself. *)
Definition index := Nat.pred (Pos.to_nat (CodedFragments.code_of_tag Source.tag)).
Lemma indexed : CodedFragments.axiom_at index = Some Source.law.
Proof.
 unfold CodedFragments.axiom_at,index. set (c:=CodedFragments.code_of_tag Source.tag).
 replace (S(Nat.pred(Pos.to_nat c))) with (Pos.to_nat c) by
  (pose proof (Pos2Nat.is_pos c);lia).
 rewrite Pos2Nat.id,(proj2(CodedFragments.tag_at_exact c Source.tag) eq_refl).
 exact (proj1(Source.accepted _ (or_intror eq_refl))).
Qed.
Theorem prefix_fails k (room:2<=k) (past:index<=k) :
 proves (OrdinalRows.tuple k) Certificate.check /\
 ~ (forall j p, j<=k -> CodedFragments.axiom_at j=Some p ->
    forall rho, HSetoidSemantics.hs_formula_denote (Ordinal.structure k) rho p).
Proof.
 split;[apply Admission.checked|]. intro all.
 apply (Ordinal.false_at k room (fun _=>HSetoidSemantics.hs_default (Ordinal.structure k))).
 intros one two;apply (all index Source.law past indexed).
Qed.
Print Assumptions prefix_fails.
Print Assumptions checked_and_rejected.
Print Assumptions counterexample.
Print Assumptions underivable.
