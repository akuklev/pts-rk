From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode FullNATInterpretation.
From PTSHw Require HWFormulaC.
From RankFragment Require Replay Publication.
From RankFragmentTarget Require Instance Functional.
Import FunctionalSyntax ListNotations.

Section Actual.
Variable dne : forall P : Prop, ~~ P -> P.
Local Notation target := (FullNATInterpretation.full_nat_translation 0 HWFormulaC.encoded_C).
Local Notation lines := (Hilbert.certificate (Instance.source dne)).
Local Notation result := (Publication.translated (Replay.inventory lines) target).

Example exact_check :
  Theories.check_proof Theories.TH lines target = true /\
  ProofCode.check_code_for Theories.TH target
    (ProofCode.encode_packet_code (ProofCode.Packet Theories.TH target lines)) = true.
Proof. split; [exact (Hilbert.certificate_ok (Instance.source dne)) | exact (Instance.encoded dne)]. Qed.

Example empty_context_R : @derives 0 [] result := Instance.exact_target dne.
Example original_typing :
  @typ nat RankSorts 0 ε (proj1_sig (Functional.witness dne))
    (FirstOrder.sentence_translation result) := proj2_sig (Functional.witness dne).
End Actual.
Print Assumptions exact_check.
Print Assumptions empty_context_R.
Print Assumptions original_typing.

From ProofSpecific Require Target.
From RankPrefix Require Escape.
From AppendixA Require FiniteCodes.
From Stdlib Require Import Lia.
(** Sharing the goal's variable-only atomic language does not by itself
    imply agreement at a quantifier across changes of rank. *)
Example field_only_limit k :
  let i := FiniteCodes.tower (S k) in
  Target.field_only Target.target = true /\ Target.field_only Escape.predicate = true /\
  ~ Escape.sees (S (S k)) i /\ Escape.sees (S (S (S k))) i.
Proof.
  intros i. split; [exact Target.target_fields|]. split; [reflexivity|].
  pose (b := FiniteCodes.tower (S (S k))).
  destruct (Escape.changes k) as [absent present].
  pose proof (FiniteCodes.tower_step (S k)).
  pose proof (FiniteCodes.tower_step (S (S k))).
  pose proof (FiniteCodes.tower_step (S (S (S k)))).
  assert (edge : FiniteCodes.member i b) by apply PeanoNat.Nat.pow2_bits_true.
  split.
  - intro seen. apply absent. apply (proj2 (Escape.selection (S (S k)) b i ltac:(unfold b;lia) ltac:(unfold i;lia))).
    auto.
  - exact (proj2 (proj1 (Escape.selection (S (S (S k))) b i ltac:(unfold b;lia) ltac:(unfold i;lia)) present)).
Qed.
Print Assumptions field_only_limit.
