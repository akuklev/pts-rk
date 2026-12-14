(** Apply the selector to the actual consistency deduction and inspect the
    outer binder of its original PTS classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Inversions.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRTheorem7.
From Hw Require Hilbert Theories ProofCode CertifiedProofSearch.
From NativeTransfer Require PTSTransfer.
From Uniform Require Selector.
From UniformLogic Require Branch Replay.
From UniformTest Require Diagram.
From ClassifierTest Require Comparison Admission.
From UniformTarget Require Actual.
Import ListNotations.
Unset Implicit Arguments.
Module F := DirectRFirstOrder.FirstOrder.

Definition interpreted (finite henkin : Branch.scheme) :=
  Diagram.sentence Selector.finite_branch finite henkin PTSTransfer.target.
Definition target_type finite henkin := F.sentence_translation (interpreted finite henkin).
Definition body finite henkin : F.formula 1 :=
  match interpreted finite henkin with F.universal b => b | _ => F.falsity end.

Lemma outer_binder finite henkin : interpreted finite henkin = F.universal (body finite henkin).
Proof. reflexivity. Qed.

Theorem no_conversion finite henkin wf_body :
  ~ def_equiv nat 0 (Admission.at_all wf_body) (target_type finite henkin).
Proof. unfold target_type. rewrite outer_binder. apply Comparison.universal_classifiers_apart. Qed.

Theorem no_retyping finite henkin wf_body t :
  @typ nat RankSorts 0 ε t (target_type finite henkin) ->
  ~ @typ nat RankSorts 0 ε t (Admission.at_all wf_body).
Proof.
  intros direct multiset. apply (no_conversion finite henkin wf_body).
  eapply uniqueness_of_typing; eassumption.
Qed.

Definition finite_control (classic : forall P : Prop, ~~P -> P) i j :
  {t : Term nat 0 | @typ nat RankSorts 0 ε t (target_type (Diagram.finite i) (Diagram.finite j))} :=
  DirectRTheorem7.Theorem7.effective_deduction _
    (Diagram.from_H Selector.finite_branch i j _ (Actual.deduction classic)).

Theorem actual_control_fails classic i j wf_body :
  ~ @typ nat RankSorts 0 ε (proj1_sig (finite_control classic i j)) (Admission.at_all wf_body).
Proof. apply (no_retyping (Diagram.finite i) (Diagram.finite j)); exact (proj2_sig (finite_control classic i j)). Qed.

(** The two remaining premise sets can be read from the reachable axioms of
    the very same H packet accepted by the numerical checker. *)
Theorem requirements (classic : forall P : Prop, ~~P -> P) finite henkin :
  exists lines code,
    Theories.check_proof Theories.TH lines PTSTransfer.target = true /\
    ProofCode.check_code_for Theories.TH PTSTransfer.target code = true /\
    (Replay.needed finite lines 0 Diagram.origin [Selector.finite_branch] ->
     Replay.needed henkin lines 0 Diagram.origin [DirectRFunctionalSyntax.FunctionalSyntax.neg Selector.finite_branch] ->
     inhabited {t : Term nat 0 | @typ nat RankSorts 0 ε t (target_type finite henkin)}).
Proof.
  destruct (Actual.checked classic []) as [out [_ [_ [checked encoded]]]].
  exists (Hilbert.certificate (CertifiedProofSearch.family_checked out)),
         (CertifiedProofSearch.family_code out). split; [exact checked|split; [exact encoded|]].
  intros l r. constructor. apply DirectRTheorem7.Theorem7.effective_deduction.
  eapply Replay.checked; [exact checked|exact l|exact r].
Qed.
Print Assumptions no_conversion.
Print Assumptions actual_control_fails.
Print Assumptions requirements.
