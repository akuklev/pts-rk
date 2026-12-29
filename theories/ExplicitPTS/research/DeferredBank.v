From Stdlib Require Import Arith.PeanoNat Lists.List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetBitVerdict Serial.
From PTSrk.ExplicitPTS.research Require Import RadixSerial RadixSingleton AdaptiveWidth.
Import ListNotations.

(** The reader visits words from the end of the stream. Its current
    bank consists of complete words followed by low halves with open
    tails. Once the first nonzero high half appears, all later arrivals
    stay complete. The open suffix is filled just once, at the end. *)
Record bank := store { complete : list (list bool); pending : list (list bool) }.

Definition put e w b :=
  match complete b with
  | [] => if fits e w
          then store [] (firstn e w :: pending b)
          else store [w] (pending b)
  | _ => store (w :: complete b) (pending b)
  end.

Definition scan e ws := fold_right (put e) (store [] []) ws.

Definition close (tail : list bool) b :=
  complete b ++ map (fun low => low ++ tail) (pending b).

Lemma high_zeros bs : forallb negb bs = true -> bs = repeat false (length bs).
Proof.
  induction bs as [|[|] tl IH]; cbn; [reflexivity|discriminate|].
  intro H. f_equal. exact (IH H).
Qed.

Lemma restore_word e w :
  length w = 2*e -> fits e w = true ->
  firstn e w ++ repeat false e = w.
Proof.
  intros L F. unfold fits in F. pose proof (high_zeros _ F) as H.
  rewrite length_skipn, L in H. replace (2*e-e) with e in H by lia.
  rewrite <- H. apply firstn_skipn.
Qed.

(** Even if a high one arrives at the last possible moment, extending
    the open suffix by precisely e zeros recovers the original bank. *)
Theorem restore e ws :
  Forall (fun w : list bool => length w = 2*e) ws ->
  close (repeat false e) (scan e ws) = ws.
Proof.
  unfold scan. induction 1 as [|w ws L _ IH]; [reflexivity|].
  cbn [fold_right]. destruct (fold_right _ _ ws) as [[|h t] ps];
    cbn [put complete pending close app] in *.
  - destruct (fits e w) eqn:F; cbn [close complete pending app map].
    + rewrite (restore_word _ _ L F), IH. reflexivity.
    + now rewrite IH.
  - exact (f_equal (cons w) IH).
Qed.

Theorem selection e ws :
  match complete (scan e ws) with
  | [] => forallb (fits e) ws = true /\ close (extra e) (scan e ws) = map (shorten e) ws
  | _ => forallb (fits e) ws = false
  end.
Proof.
  unfold scan. induction ws as [|w ws IH]; [split; reflexivity|].
  cbn [fold_right]. destruct (fold_right _ _ ws) as [[|h t] ps];
    cbn [put complete pending close app forallb map] in *.
  - destruct IH as [F C]. rewrite F, andb_true_r.
    destruct (fits e w); cbn [complete close pending app map].
    + split; [reflexivity|]. now rewrite C.
    + reflexivity.
  - now rewrite IH, andb_false_r.
Qed.

Definition finish e b :=
  match complete b with
  | [] => (1, close (extra e) b)
  | _ => (2, close (repeat false e) b)
  end.

Theorem exact_bank e ws :
  Forall (fun w : list bool => length w = 2*e) ws ->
  finish e (scan e ws) =
    if forallb (fits e) ws then (1,map (shorten e) ws) else (2,ws).
Proof.
  intro W. pose proof (selection e ws) as S.
  unfold finish. destruct (complete (scan e ws)).
  - destruct S as [F C]. now rewrite F, C.
  - now rewrite S, (restore _ _ W).
Qed.

Definition read_bank ws :=
  let e := NetBits.exponent (length ws) in
  let '(c,out) := finish e (scan e ws) in judge c out.

Definition serial input :=
  match front 2 input with
  | Pack (Answer t) => read_bank (flat_map RadixSingleton.word (NetWords.words t))
  | _ => false
  end.

Lemma decode ws k :
  flat_map RadixSingleton.word (map NetBits.stream ws ++ repeat Blank k) = ws.
Proof.
  rewrite flat_map_app.
  assert (B : flat_map RadixSingleton.word (repeat Blank k) = [])
    by (induction k; cbn; auto).
  rewrite B, app_nil_r. induction ws as [|w ws IH]; [reflexivity|].
  cbn [map flat_map]. rewrite IH. destruct w; cbn; [reflexivity|].
  now rewrite field_stream.
Qed.

Theorem serial_agrees input : serial input = adaptive_serial input.
Proof.
  unfold serial, adaptive_serial.
  destruct (bracket 2 (length input) ltac:(lia)) as [q [L U]].
  destruct (Nat.eq_dec (length input) (bits 2 q)) as [E|Bad].
  - set (ws := chunks q (width 2 q) input).
    destruct (@chunk_spec q (width 2 q) input E) as [In [Count W]].
    fold ws in In, Count, W.
    assert (Size : Forall (fun w : list bool => length w = width 2 (length ws)) ws)
      by now rewrite Count.
    destruct (@serial_bit_bank 2 ws ltac:(lia) Size) as [d [t [Run [_ [Data Bound]]]]].
    rewrite <- In, (@front_done 2 (concat ws) d (Pack (Answer t)) Run) by (try reflexivity; lia).
    rewrite Data, decode. unfold read_bank, adaptive. cbv zeta.
    rewrite (exact_bank _ _ Size). now destruct (forallb _ ws).
  - assert (Impossible : forall j, length input <> bits 2 j).
    { intros j. destruct (Nat.le_gt_cases j q).
      - pose proof (monotone_bits 2 j q H). lia.
      - pose proof (monotone_bits 2 (S q) j H). lia. }
    destruct (serial_bit_reject 2 input ltac:(lia) Impossible) as [d [Run Bound]].
    rewrite (@front_done 2 input d Rejected Run) by (try reflexivity; lia). reflexivity.
Qed.

Theorem accepts input :
  serial input = true <->
  exists ws, concat ws = input /\
    Forall (fun w : list bool => length w = width 2 (length ws)) ws /\
    accepts_words false (map number ws).
Proof. rewrite serial_agrees. apply AdaptiveWidth.serial_exact. Qed.

Print Assumptions restore.
Print Assumptions selection.
Print Assumptions exact_bank.
Print Assumptions serial_agrees.
Print Assumptions accepts.
