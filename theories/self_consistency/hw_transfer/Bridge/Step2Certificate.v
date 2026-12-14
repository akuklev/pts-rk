(** The only project proof input is the literal Step 2 EA deduction. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories Hilbert ProofCode.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic ArithmeticCutCheckerTrace.
From PTSHw Require Import HWFormulaC HWCheckerTransfer.
From Bridge Require Import HilbertGuard.
Import ListNotations.

Definition step2_certificate (classic : forall P : Prop, ~~P -> P)
    (d : ElementaryArithmetic.derives [] ArithmeticCutCheckerTrace.consistency) :
    Checked (axiom_formula TEA) source_2S :=
  checked_source (hilbert_guard_equivalence classic) d.

Theorem step2_code_checked classic d :
  let cert := certificate (step2_certificate classic d) in
  check_code_for TEA source_2S (encode_packet_code (Packet TEA source_2S cert)) = true.
Proof. cbn zeta; rewrite check_code_encode; apply certificate_ok. Qed.
Print Assumptions step2_certificate.
Print Assumptions step2_code_checked.
