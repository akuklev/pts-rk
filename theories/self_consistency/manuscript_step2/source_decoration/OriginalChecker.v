(** Apply the manuscript argument to the exact original binary proof checker. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ExplicitBinaryProofs ExplicitProofChecker
 ExplicitProofReconstruction ExplicitRuleCodes NativeProofCodes ProofBinaryCodec.
From ManuscriptSourceDecoration Require Import Elaboration.

Theorem raw_bottom c : ExplicitProofChecker.accepts_bottom c = false.
Proof.
  destruct (ExplicitProofChecker.accepts_bottom c) eqn:H; [|reflexivity].
  unfold ExplicitProofChecker.accepts_bottom in H; apply andb_true_iff in H as [C B].
  destruct (ExplicitProofReconstruction.recover c C) as [j [J D]].
  unfold ExplicitProofChecker.bottom_claim in B; rewrite <-J,ExplicitRuleCodes.judgment_roundtrip in B.
  destruct j as [n G|n G t T|n G s t T]; try discriminate.
  destruct n; [|discriminate]; dependent elimination G.
  apply NativeProofCodes.term_eqb_correct in B; subst T.
  exact (False_rect _ (source_bottom_empty t D)).
Qed.

Theorem binary_bottom p : ExplicitBinaryProofs.proof_of_bottom p = false.
Proof. unfold ExplicitBinaryProofs.proof_of_bottom; destruct (ProofBinaryCodec.decode p); auto using raw_bottom. Qed.

Print Assumptions binary_bottom.
