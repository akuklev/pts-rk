(** A necessary *numerical search stage*, before any runtime estimate. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Lia.
From Hw Require Import Theories ProofCode CertifiedProofSearch FullNATInterpretation.
From PTSHw Require HWFormulaC.

Theorem stage_floor T p bound entry :
  bounded_proof_search T (fun _ => p) bound = Some entry ->
  2 ^ formula_bit_length p < bound.
Proof.
 intro found. apply bounded_proof_search_sound in found as [_ [inside [_ code]]].
 rewrite code in inside.
 refine (Nat.le_lt_trans _ _ _ _ inside).
 eapply Nat.le_trans; [|apply (proj1 (packet_code_bounds _))].
 apply Nat.pow_le_mono_r; [lia|exact (packet_target_bit_bound (Packet T p (entry_certificate entry)))].
Qed.

Theorem no_target_in_square bound :
  let p := full_nat_translation 0 HWFormulaC.encoded_C in
  bound <= 2 ^ formula_bit_length p ->
  bounded_proof_search TH (fun _ => p) bound = None.
Proof.
 intros p small. destruct (bounded_proof_search TH (fun _ => p) bound) as [e|] eqn:found;
 [apply stage_floor in found; lia|reflexivity].
Qed.

Print Assumptions stage_floor.
Print Assumptions no_target_in_square.
