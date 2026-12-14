(** The schedule and both normalization trace bounds use the bit length
    of the original accepted binary input. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ExplicitRuleCodes ExplicitSourceRanks
 ExplicitCompressedCompiler ExplicitSourceCompression ExplicitCompressedSize ExplicitBinaryProofs ProofBinaryCodec.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels DegreePass PassBounds.
From ManuscriptSourceDecoration Require Import SourceCut Formation Regular Coherence Elaboration SourcePass.

Definition source_context n : forall (G : Ctx nat n), E.wf G -> {D & faithful G D}.
Proof.
  induction n as [|n IH]; intros G w; dependent elimination w.
  - exists empty; intros i; inversion i.
  - destruct (IH _ (ctx_of t)) as [D H].
    exists (extend D (tag t) a); exact (under_binder _ _ _ _ _ t H).
Defined.

Section Accepted.
Variable p : nat.
Variable c : StructuralCodes.code.
Variable decode : ProofBinaryCodec.decode p = Some c.
Variable accepted : ExplicitBinaryProofs.proof_check p = true.
Variable n : nat.
Variable G : Ctx nat n.
Variables t A : Term nat n.
Variable conclusion : ExplicitProofChecker.claim c = ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment G t A).

Definition checked : ExplicitProofChecker.check c = true.
Proof. unfold ExplicitBinaryProofs.proof_check in accepted; rewrite decode in accepted; exact accepted. Qed.

Local Abbreviation input := (ExplicitCompressedCompiler.accepted_derivation c checked n G t A conclusion).
Local Abbreviation compressed := (ExplicitSourceCompression.compress_typing input).
Local Abbreviation length := (ProofBinaryCodec.bitlength p).
Local Abbreviation stages := (S length).
Local Abbreviation initial := (marked_source compressed).
Local Abbreviation result := (rounds stages initial).

Theorem bounded_run :
 (normal (subject result) = true) *
 trace (Bounds.tower stages length) (tag compressed) (count stages initial) (subject result) *
 (count stages initial <= Bounds.tower stages (2*length+1)).
Proof.
  pose proof (proj1 (ProofBinaryCodec.decoded_size p c decode)) as L.
  pose proof (ExplicitCompressedCompiler.typing_fields _ _ _ _ input) as M.
  pose proof (ExplicitCompressedCompiler.accepted_size c checked n G t A conclusion) as Sz.
  assert (cap : ExplicitSourceRanks.typing_literals compressed <= length).
  { unfold ExplicitSourceCompression.compress_typing; eapply (proj1 (proj2 ExplicitSourceRanks.compressed_literals)).
    intro r; eapply Nat.le_trans; [exact (ExplicitCompressedCompiler.original_rank_support c checked n G t A conclusion r)|lia]. }
  destruct (source_context _ _ (ctx_of compressed)) as [D H].
  destruct (regular compressed) as [g F].
  destruct (normalization _ _ _ _ compressed D H g F stages ltac:(lia)) as [[[_ N] tr] B].
  rewrite ExplicitCompressedSize.relabel_nodes in tr,B.
  split; [split; [exact N|eapply (enlarge _ (Bounds.tower stages (Bounds.nodes t))); [apply Bounds.tower_monotone;lia|exact tr]]|].
  eapply Nat.le_trans; [exact B|apply Bounds.tower_monotone;lia].
Defined.
End Accepted.

Print Assumptions bounded_run.
