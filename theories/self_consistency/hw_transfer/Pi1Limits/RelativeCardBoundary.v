(** On the actual finite H models, relative H laws always hold. A natural
    anchor at all margins, or any inhabitant of the cardinal core, forces B.
    The missing rank appears exactly one step above k at ordinal zero. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories HSetoidSemantics.
From AppendixA Require FiniteModel FiniteCodes.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardOrdinals RelativeCardCore.
Unset Implicit Arguments.
Module F := FiniteModel.
Section Level.
Variable B:Prop.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation sat := (hs_formula_denote M).
Local Abbreviation rank := (RelativeDomain.rank B M).
Local Abbreviation bound := (FiniteCodes.tower).
Lemma finite_read p : forall v, reads v p <-> sat v p \/ B.
Proof.
  induction p as [a c|f a|f a c|f a c d|p ih q jh|p ih|p ih];intro v.
  1-4: match goal with |- reads ?env ?atom <-> _ =>
    change (J (sat env atom) <-> sat env atom \/ B);
    destruct (F.sat_dec k atom env); unfold RelativeR.J;tauto end.
  - change ((reads v p -> reads v q) <-> (sat v p -> sat v q) \/ B).
    rewrite ih,jh. destruct (F.sat_dec k p v); tauto.
  - change ((reads v p -> B) <-> (~sat v p) \/ B).
    rewrite ih. destruct (F.sat_dec k p v);tauto.
  - change ((forall x,reads (hs_extend M x v) p) <-> (forall x,sat (hs_extend M x v) p) \/ B).
    split;[|intros [all|b] x;apply ih;auto]. intro all.
    destruct (F.sat_dec k (All p) v) as [yes|no];[now left|right].
    assert (bad : exists x, sat (hs_extend M x v) (Not p)).
    { apply (proj1 (F.den_ex k v (Not p))). intro none. apply no.
      intro x. destruct (F.sat_dec k p (hs_extend M x v));[assumption|].
      exfalso;exact (none x n). }
    destruct bad as [x bad]. destruct (proj1 (ih _) (all x));[contradiction|assumption].
Qed.
Theorem laws : RelativeRecovery.laws B M.
Proof. intros tag p ax v. apply finite_read. left. exact (F.base_model k tag p ax v). Qed.
Lemma rank_room n : forall x, rank n x -> J (F.val k x < bound (S k - n)).
Proof.
  induction n as [|n ih];intros x high reject.
  - apply reject. rewrite Nat.sub_0_r. apply F.bound.
  - apply high. intros [y [edge hy]]. apply (ih y hy). intro fits. apply edge. intro xy.
    destruct (Nat.le_gt_cases n k) as [within|outside].
    + replace (S k - n) with (S (k-n)) in fits by lia. apply reject.
      replace (S k - S n) with (k-n) by lia.
      exact (proj1 (FiniteCodes.low_bits _ _) fits _ xy).
    + replace (S k - n) with 0 in fits by lia. inversion fits.
Qed.
Lemma realizes n : forall i (fits:i<=k), i+n<=k -> rank n (F.ordinal_element k i fits).
Proof.
  induction n;intros i fits room.
  - apply RelativeHLogic.refl,laws.
  - apply RelativeR.unit. assert (next : S i<=k) by lia. exists (F.ordinal_element k (S i) next).
    split;[apply RelativeR.unit;apply FiniteCodes.ordinal_succ;now left|apply IHn;lia].
Qed.
Theorem sharp : (exists x, rank k x) /\ ((exists x, rank (S k) x) <-> B).
Proof.
  split;[exists (F.ordinal_element k 0 (Nat.le_0_l k));apply realizes;lia|]. split.
  - intros [x high]. apply (rank_room (S k) x high). rewrite Nat.sub_diag. intro impossible;inversion impossible.
  - intro b. exists (F.base k). exact (fun _=>b).
Qed.
Theorem core_inhabited : (exists x,RelativeCardCore.core B M x) <-> B.
Proof.
  split;[|intro b;exists (F.base k);exact (fun _=>b)]. intros [x cx]. apply cx.
  intros [a [[_ heights] _]]. apply (proj1 (proj2 sharp)). exists a;apply heights.
Qed.
End Level.
Theorem unanchored_fails :
 ~ (forall B M, RelativeRecovery.laws B M -> RelativeR.J B (exists x, RelativeCardCore.core B M x)).
Proof.
  intro claim. apply (claim False (F.model 0) (laws False 0)),(proj1 (core_inhabited False 0)).
Qed.
Print Assumptions laws.
Print Assumptions sharp.
Print Assumptions unanchored_fails.
