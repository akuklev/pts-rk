(** The repaired stopped interpretation and the continuing rank interpretation
    realize the same closed, checker-accepted Hw instance. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require ProofCode Theories.
From UniformLogic Require Branch.
From ClosedCut Require Stopped Finite.
From Uniform Require Language.
From TableHierarchy Require Language.
From ModelChoice Require Virtual Selected.
From ModelPacking Require Registers.
From RankCountermodel Require Certificate.
From Algebraic Require Admission Selection.
From RankCut Require Hierarchy Names Standard.
Import FirstOrder FunctionalSyntax ListNotations.
Definition claim := Certificate.claim.
Definition finite_side := @Finite.assertion 0 (Registers.later(TableHierarchy.Language.sentence claim)).
Definition selected := Branch.choose (Virtual.stopped Stopped.law) finite_side (Hierarchy.sentence claim).

Theorem realized : derives [] selected.
Proof. apply conjunction_intro.
 - apply Finite.publish. intros n G b xs report.
   rewrite (Registers.formula_at _ n _ (SelectedModel.Certificate.table xs) (fun _=>eq_refl)).
   exact(proj1(Selection.inherited G b xs report)).
 - apply implication_intro. apply weakening with (Γ:=[]);[exact Hierarchy.hierarchy|intros A impossible;inversion impossible].
Qed.

Theorem checked :
 Theories.check_proof Theories.TH Certificate.lines claim = true /\
 ProofCode.check_code_for Theories.TH claim (ProofCode.encode_packet_code
  (ProofCode.Packet Theories.TH claim Certificate.lines)) = true /\ derives [] selected.
Proof. destruct Certificate.accepted as [lines code];repeat split;try assumption;apply realized. Qed.
Print Assumptions checked.
