(** One closed selector. Both the boundary and its chosen capacity are bound
    outside the entire positive translation. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Hw Require Syntax Theories.
From Uniform Require Selector.
From UniformReadback Require Boundary.
From UniformTarget Require Cut.
From UniformLogic Require Branch.
From UniformTest Require Admission Diagram Endpoint Separation.
From UniformEmpty Require Carrier Presentation Deduction.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation v0 := (variable fzero).
Local Abbreviation v1 := (variable (fsucc fzero)).

Definition at_selected_level rows p : formula 0 :=
  existential (conjunction (Selector.boundary v0)
    (existential (conjunction (Selector.level v1 v0)
      (Presentation.translate rows (Carrier.segment v0) Diagram.origin p)))).
Definition at_cut rows p : formula 0 := conjunction Selector.closed_branch
  (Presentation.translate rows Carrier.cut Diagram.origin p).
Definition selected fin succ p := Branch.choose Selector.finite_branch
  (at_selected_level fin p) (at_cut succ p).
Definition classifier := selected Presentation.guarded_order Presentation.guarded_order.

Local Lemma assemble fin succ p
 (run : forall rows n G (c : Carrier.carrier n) env, derives G (Carrier.domain c zero) ->
     derives G (Presentation.translate rows c env p)) : derives [] (selected fin succ p).
Proof.
 apply conjunction_intro; apply implication_intro.
 - eapply Deduction.ex_map; [exact (Branch.here [] Selector.finite_branch)|].
   apply conjunction_intro; [apply Branch.here|].
   eapply Deduction.ex_map; [apply (Boundary.level_from_good _ v0);
     eapply conjunction_left; apply Branch.here|].
   apply conjunction_intro; [apply Branch.here|].
   apply run, (Carrier.zero_at_level _ v1 v0), Branch.here.
 - apply conjunction_intro.
   + eapply implication_elim; [apply Boundary.unless_stopped|apply Branch.here].
   + apply run,Carrier.zero_cut.
Qed.

Lemma separate_all rows {n} G (c : Carrier.carrier n) env
 (zero_in : derives G (Carrier.domain c zero)) :
 derives G (Presentation.translate rows c env Separation.claim).
Proof.
 eapply implication_elim; [|exact zero_in]. apply implication_intro, universal_intro, implication_intro.
 apply Deduction.separate. apply hypothesis; right; left.
 destruct c; cbn [Carrier.lift Carrier.domain Order.member neg frename trename].
 - reflexivity.
 - exact (Cut.rename_good (@fsucc n) zero).
Qed.

Theorem separation_any fin succ : derives [] (selected fin succ Separation.claim).
Proof. apply assemble. intros. now apply separate_all. Qed.

Theorem empty_any fin succ : derives [] (selected fin succ (Admission.admitted 0)).
Proof. apply assemble. intros. apply Deduction.from_separation, Deduction.separate; assumption. Qed.

Theorem separation_R : derives [] (classifier Separation.claim).
Proof. apply separation_any. Qed.
Theorem empty_R : derives [] (classifier (Admission.admitted 0)).
Proof. apply empty_any. Qed.

Definition separation_PTS : UniformTest.Endpoint.witness (classifier Separation.claim) :=
  DirectRTheorem7.Theorem7.effective_deduction _ separation_R.
Definition empty_PTS : UniformTest.Endpoint.witness (classifier (Admission.admitted 0)) :=
  DirectRTheorem7.Theorem7.effective_deduction _ empty_R.

Theorem base_H_to_R :
  Theories.Provable Theories.TH (Admission.admitted 0) /\
  (exists lines, Theories.check_proof Theories.TH lines (Admission.admitted 0) = true) /\
  derives [] (classifier (Admission.admitted 0)).
Proof. exact (conj Admission.zero_in_H (conj Admission.zero_checked empty_R)). Qed.

Print Assumptions separation_any.
Print Assumptions empty_any.
Print Assumptions separation_PTS.
Print Assumptions empty_PTS.
Print Assumptions base_H_to_R.
