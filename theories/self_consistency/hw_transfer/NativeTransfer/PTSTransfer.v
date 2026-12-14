(** Apply both original checkers and the native zero-margin proof translator
    to the actual PTS checker formula and its project-specific Step 2 proof. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Hilbert Theories ProofCode CertifiedProofSearch FullNATInterpretation
  CertifiedForwardTranslation.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic ArithmeticCutCheckerTrace.
From PTSHw Require Import HWFormulaC.
From Bridge Require Import Step2Certificate.
Import ListNotations.

Definition target := full_nat_translation 0 encoded_C.

Theorem transfer_step2 (classic : forall P : Prop, ~~P -> P)
    (d : ElementaryArithmetic.derives [] ArithmeticCutCheckerTrace.consistency)
    (candidates : list (nat * proof_data axiom_tag)) :
    let source := certificate (step2_certificate classic d) in
    exists output,
      translate_ea_2s classic encoded_C source candidates = Some output /\
      checked_margin output = 0 /\
      check_proof TH (certificate (family_checked output)) target = true /\
      check_code_for TH target (family_code output) = true.
Proof.
  cbn zeta.
  destruct (translate_ea_2s_total classic encoded_C
    (certificate (step2_certificate classic d)) candidates
    encoded_C_guard (certificate_ok (step2_certificate classic d))) as [out returned].
  exists out; split; [exact returned|].
  exact (translate_ea_2s_sound classic encoded_C _ candidates out returned).
Qed.
Print Assumptions transfer_step2.
