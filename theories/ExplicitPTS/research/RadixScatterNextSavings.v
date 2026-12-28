From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk.ExplicitPTS.research Require RadixScatterNextRender RadixScatterNextAtlasPackets
  RadixScatterNextShared RadixScatterNextDonor RadixScatterNextProbe
  RadixScatterNextResolve RadixScatterNextEmit RadixScatterNextMultiPiece.
Import ListNotations.

(** The cut at 13 in block 1 of width 8 gives a right half starting at
    12. View 2 uses group 3. The write and the request have identical
    address bits in wire order and opposite tags. *)
Example two_keys cap home :
  let right := RadixScatterNextEmit.child_point true 5 3 13 1 2 true in
  let address := [false; false; true; true; false] ++ [true; true; false; false; false] in
  fst (RadixScatterNextDonor.pair 5 3 cap (RadixScatterNextResolve.Segment 12 13 0)) =
    false :: address /\
  fst (RadixScatterNextProbe.pair 5 (RadixScatterNextMultiPiece.group right)
    (RadixScatterNextMultiPiece.offset right) home) = true :: address.
Proof. split; reflexivity. Qed.

Local Abbreviation now_cost := RadixScatterNextRender.bill.
(** Compare the linear trace from Raw to Banks with the old schedule
    that rebuilt each position before attaching the group. [nd] counts
    sources (including the sentinel), [np] counts parent rows. *)
Definition previous f h nd np := (12*f+18)*nd+(34*f+2*h+47)*np+5.
Theorem saved f h nd np :
  previous f h nd np = now_cost f h nd np + (3*f+5)*nd + (16*f+22)*np.
Proof. unfold previous, now_cost; nia. Qed.

Theorem renderer_reduction f h nd np : h <= f -> 0 < nd ->
  100*now_cost f h nd np <= 81*previous f h nd np.
Proof. intros H D; unfold previous, now_cost; nia. Qed.

Local Abbreviation count := RadixScatterNextShared.A.count.
Local Abbreviation height := RadixScatterNextAtlasPackets.height.
Local Abbreviation donors := RadixScatterNextAtlasPackets.ds.
Local Abbreviation parents := RadixScatterNextAtlasPackets.ps.
Corollary on_batches j f c vs : count (S j) c vs < 2^f ->
  let h := height j c vs in
  let nd := length (donors f vs) in
  let np := length (parents (S j) c vs) in
  100*now_cost f h nd np <= 81*previous f h nd np.
Proof.
  intro Fit; apply renderer_reduction.
  - unfold height, RadixScatterNextShared.A.F.home_width; apply Nat.log2_up_le_pow2; lia.
  - unfold donors; cbn [length]; lia.
Qed.
Print Assumptions two_keys.
Print Assumptions saved.
Print Assumptions on_batches.

(** Compared with the immediately preceding schedule, the writes are
    unchanged. Each positive-width parent prepares both children. *)
Definition separate f h nd np := (9*f+13)*nd+(27*f+2*h+38)*np+5.
Theorem paired_batch f h nd np :
 separate f h nd np = now_cost f h nd np + (9*f+13)*np.
Proof. unfold separate,now_cost;nia. Qed.

Theorem parent_saving f h : h <= f ->
 100*(18*f+2*h+20) < 69*(27*f+2*h+33).
Proof. lia. Qed.
Print Assumptions paired_batch.
Print Assumptions parent_saving.
