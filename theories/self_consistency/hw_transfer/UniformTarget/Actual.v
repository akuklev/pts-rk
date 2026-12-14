(** Use the project's closed Step 2 deduction as the source for the
    uniform-interpretation test.  Both checker equations concern the same
    H output and the original full-NAT translation. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Hilbert Theories ProofCode CertifiedProofSearch FullNATInterpretation
  CertifiedForwardTranslation.
From PTSHw Require Import HWFormulaC.
From Bridge Require Import Step2Certificate.
From NativeTransfer Require Import PTSTransfer.
From ManuscriptStepTwo Require Endpoint.
Import ListNotations.

Theorem checked (classic : forall P : Prop, ~~P -> P) candidates :
  let source := certificate (step2_certificate classic Endpoint.consistency) in
  exists out,
    translate_ea_2s classic encoded_C source candidates = Some out /\
    checked_margin out = 0 /\
    check_proof TH (certificate (family_checked out))
      (full_nat_translation 0 encoded_C) = true /\
    check_code_for TH (full_nat_translation 0 encoded_C) (family_code out) = true.
Proof. exact (transfer_step2 classic Endpoint.consistency candidates). Qed.

Theorem deduction (classic : forall P : Prop, ~~P -> P) :
  Provable TH (full_nat_translation 0 encoded_C).
Proof.
  destruct (checked classic []) as [out [_ [_ [_ accepted]]]].
  exact (code_checker_sound _ _ _ accepted).
Qed.

Print Assumptions checked.
Print Assumptions deduction.
