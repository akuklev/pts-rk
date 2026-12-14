From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Hilbert Theories ProofCode RelationalInterpretation HInterpretation.
From Hw.generated Require Import HFullNatGraphSyntax ForwardCandidateCertificates.
Require Import HInterpretCertificate.
Import ListNotations.

(** The literal two defining bodies from Hw.FullNATInterpretation, at margin
    zero and with the supplied closed successor-nonzero predicate sentence. *)
Definition successor_target := translate (h_nat_interpretation 0
  h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template)
  forward_demo_phi.

Example successor_packet_inclusion :
  let d := forward_demo_h_certificate in
  let input := encode_packet_code (Packet TH successor_target d) in
  let output := encode_packet_code (Packet THFinite successor_target d) in
  length d = 226 /\ check_proof TH d successor_target = true /\
  include_code successor_target input = Some output /\
  check_code_for THFinite successor_target output = true.
Proof.
  cbv zeta. pose proof (forward_demo_h_arithmetic_graphs
    h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template) as H.
  fold successor_target in H. split; [reflexivity|]. split; [exact H|]. split.
  - apply include_code_exact. exists forward_demo_h_certificate. auto.
  - rewrite check_code_encode. now apply include_proof.
Qed.

(** A separation with an unbounded quantifier and a parameter. Closing that
    parameter by Gen and instantiating it at V(x) exercises both binders. *)
Definition sep_body := Ex (And (mem (Var 1) (Var 0)) (mem (Var 2) (Var 0))).
Definition sep_instance := separation_formula (Var 0) sep_body.
Definition sep_at_v := separation_formula (vh (Var 0))
  (Ex (And (mem (Var 1) (Var 0)) (mem (vh (Var 2)) (Var 0)))).
Definition sep_proof : proof_data axiom_tag :=
  [Line sep_instance (Ax (HSep (Var 0) sep_body));
   Line (All sep_instance) (Gen 0);
   Line (Imp (All sep_instance) sep_at_v) (Ax (LInstantiate sep_instance (vh (Var 0))));
   Line sep_at_v (MP 2 1);
   Line (All sep_at_v) (Gen 3)].

Example separation_packet_checks :
  let p := All sep_at_v in
  boundedb sep_body = false /\ closed p = true /\
  include_code p (encode_packet_code (Packet TH p sep_proof)) =
    Some (encode_packet_code (Packet THFinite p sep_proof)) /\
  check_code_for THFinite p (encode_packet_code (Packet THFinite p sep_proof)) = true.
Proof. vm_compute. repeat split. Qed.

(** For each external n, the one-line numeral certificate distinguishes the
    checkers. This concerns that particular line, irrespective of whether
    some other base-H derivation proves the same sentence. *)
Example numeral_line n :
  let p := Ex (numeral n) in
  let d := ax_certificate (HNumeral n) p in
  check_proof TH d p = false /\ check_proof THFinite d p = true.
Proof. split; [reflexivity|apply check_ax, numeral_axiom_accepted]. Qed.

Print Assumptions successor_packet_inclusion.
Print Assumptions separation_packet_checks.
Print Assumptions numeral_line.
