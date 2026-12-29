From Stdlib Require Import Arith.PeanoNat Lists.List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd.
From PTSrk.ExplicitPTS Require RecordCodec NetALU.
From PTSrk.ExplicitPTS.research Require Import RadixSerial RadixSingleton AdaptiveWidth.
From PTSrk.ExplicitPTS.research Require DeferredBank.
Import ListNotations.

(** The direct checker counts records. The word bank retains its original
    shape and its own word count q. The first bound includes the exclusive
    end of the last record. The next two cover scope steps and names. *)
Theorem record_capacity q :
  let k := exponent q - 2 in
  q / 4 < 2^k /\ 8 * (q / 4) + 1 < 2^(k+4) /\ 2*q < 2^(k+3).
Proof.
  set (k := exponent q - 2). cbv zeta.
  pose proof (proj2 (ex_bound q)) as Size.
  assert (Room : q < 4 * 2^k).
  { apply Nat.lt_le_trans with (2^exponent q); [lia|].
    change (2^exponent q <= 2^2 * 2^k).
    rewrite <- Nat.pow_add_r. apply Nat.pow_le_mono_r; unfold k; lia. }
  assert (Rows : q / 4 < 2^k) by (apply Nat.Div0.div_lt_upper_bound; exact Room).
  rewrite !Nat.pow_add_r. change (q/4 < 2^k /\ 8*(q/4)+1 < 2^k * 16 /\ 2*q < 2^k * 8). lia.
Qed.

Definition heads k (ws : list (list bool)) := map (firstn k) ws.
Definition refund (w : list bool) := w ++ [false; false].

(** The six-bit dispatch is independent of every pending tail. The
    stronger statement includes the two replacements of opcode bits. *)
Lemma dispatch_heads k ws :
  6 <= k ->
  dispatch (heads k ws) =
  let '(mode, out) := dispatch ws in (mode, heads k out).
Proof.
  intro K. destruct ws as [|a [|p [|i [|r [|b tail]]]]]; try reflexivity.
  unfold heads. cbn [map dispatch].
  rewrite !firstn_firstn, Nat.min_l by lia.
  destruct (list_eq_dec _ (firstn 6 a) bits57); [|reflexivity].
  destruct (list_eq_dec _ (firstn 6 b) bits56); [|reflexivity].
  cbn [map]. rewrite !skipn_firstn_comm, !firstn_app.
  rewrite (firstn_all2 bits48 K), (firstn_all2 bits40 K). reflexivity.
Qed.

Lemma head_number k w :
  fits k w = true -> number (firstn k w) = number w.
Proof.
  intro F. pose proof (NetALU.number_app (firstn k w) (skipn k w)) as L.
  rewrite firstn_skipn, (clear_number _ F), Nat.mul_0_r, Nat.add_0_r in L.
  symmetry. exact L.
Qed.

Lemma head_values k ws :
  forallb (fits k) ws = true -> map number (heads k ws) = map number ws.
Proof.
  induction ws as [|w ws IH]; [reflexivity|].
  cbn [forallb heads map]. rewrite andb_true_iff. intros [W T].
  rewrite (head_number _ _ W). f_equal. exact (IH T).
Qed.

(** If dispatch chooses the library, reattach both zeros. *)
Theorem restore_low e ws :
  2 <= e ->
  Forall (fun w : list bool => length w = e) ws ->
  forallb (fits (e-2)) ws = true ->
  map refund (heads (e-2) ws) = ws.
Proof.
  intros E Lengths. induction Lengths as [|w ws Len _ IH]; [reflexivity|].
  cbn [forallb]. rewrite andb_true_iff. intros [W T].
  change (refund (firstn (e-2) w) :: map refund (heads (e-2) ws) = w :: ws).
  rewrite (IH T). f_equal. unfold refund.
  pose proof (DeferredBank.high_zeros _ W) as Z.
  rewrite length_skipn, Len in Z. replace (e-(e-2)) with 2 in Z by lia.
  change (skipn (e-2) w = [false;false]) in Z.
  rewrite <- Z. apply firstn_skipn.
Qed.

(** The physical counter probe may decline to shorten even at large
    widths. A leading triple followed by another mark certifies at
    least four pairs, hence e >= 9 in the odd case. A different grouping
    of the same count can miss that pattern. The enable bit is arbitrary. *)
Definition eligible enabled e ws :=
  enabled && (9 <=? e) && Nat.odd e && forallb (fits (e-2)) ws.

Definition close_low enabled e ws :=
  if eligible enabled e ws then
    let hs := heads (e-2) ws in
    if fst (dispatch hs) then hs else map refund hs
  else ws.

Lemma low_values enabled e ws : map number (close_low enabled e ws) = map number ws.
Proof.
  unfold close_low. destruct (eligible enabled e ws) eqn:B; [|reflexivity].
  apply andb_true_iff in B as [_ F]. cbv zeta.
  destruct (fst (dispatch _)); [now apply head_values|].
  rewrite map_map. transitivity (map number (heads (e-2) ws)).
  - apply map_ext. intro w. unfold refund.
    rewrite NetALU.number_app. change (number w + 2^length w * 0 = number w). lia.
  - now apply head_values.
Qed.

Lemma dispatch_shape e ws :
  6 <= e -> Forall (fun w : list bool => length w = e) ws ->
  let out := snd (dispatch ws) in
  length out = length ws /\ Forall (fun w : list bool => length w = e) out.
Proof.
  intros K Size. destruct ws as [|a [|p [|i [|r [|b tail]]]]];
    try (split; [reflexivity|exact Size]).
  unfold dispatch.
  destruct (list_eq_dec _ (firstn 6 a) bits57); [|split; [reflexivity|exact Size]].
  destruct (list_eq_dec _ (firstn 6 b) bits56); [|split; [reflexivity|exact Size]].
  cbn [snd]. split; [reflexivity|].
  repeat rewrite Forall_cons_iff in *. rewrite !length_app, !length_skipn.
  cbn [length bits40 bits48]. intuition lia.
Qed.

(** On the low branch the guard implies odd e, so the reader has added
    no padding. Its output meets the shape premise of direct_bank. *)
Theorem low_scan enabled ws out :
  let e := exponent (length ws) in
  Forall (fun w : list bool => length w = 2*e) ws ->
  DeferredBank.finish e (DeferredBank.scan e ws) = (1,out) ->
  eligible enabled e out = true ->
  length out = length ws /\ map number out = map number ws /\
  Forall (fun w : list bool => length w = e) out.
Proof.
  intros e Size Scan G. rewrite (DeferredBank.exact_bank _ _ Size) in Scan.
  destruct (forallb (fits e) ws) eqn:F; [|discriminate].
  inversion Scan; subst out. split; [apply length_map|].
  split; [now apply preserve_bank|].
  unfold eligible in G. rewrite !andb_true_iff in G.
  destruct G as [[_ Odd] _]. rewrite <- Nat.negb_even, negb_true_iff in Odd.
  rewrite Forall_map, Forall_forall. intros x I.
  rewrite Forall_forall in Size. rewrite (word_width _ _ (Size x I)).
  unfold narrow_width, extra. rewrite Odd. apply Nat.add_0_r.
Qed.

(** The direct decision sees a bank of odd width k. The complete rows
    after retagging have exactly the count used in the capacity bound.
    This includes malformed banks and does not presume lexical success. *)
Theorem direct_bank enabled ws :
  let q := length ws in let e := exponent q in let k := e-2 in
  Forall (fun w : list bool => length w = e) ws ->
  eligible enabled e ws = true -> fst (dispatch ws) = true ->
  let shortened := close_low enabled e ws in
  let out := snd (dispatch shortened) in
  map number shortened = map number ws /\
  fst (dispatch shortened) = true /\ Nat.odd k = true /\
  Forall (fun w : list bool => length w = k) out /\
  length (RecordCodec.records (map number out)) = q/4 /\ q/4 < 2^k.
Proof.
  intros q e k Size G Direct shortened out.
  pose proof G as H. unfold eligible in H. rewrite !andb_true_iff in H.
  destruct H as [[[_ Min] Odd] _]. apply Nat.leb_le in Min.
  assert (K : 6 <= k) by (unfold k; lia).
  assert (Chosen : fst (dispatch (heads k ws)) = true).
  { rewrite dispatch_heads by exact K. destruct (dispatch ws). exact Direct. }
  split; [apply low_values|]. unfold out, shortened, close_low.
  rewrite G. cbv zeta. fold k. rewrite Chosen.
  split; [exact Chosen|]. split.
  - unfold k. rewrite Nat.odd_sub by lia. now rewrite Odd.
  - assert (Lengths : Forall (fun w : list bool => length w = k) (heads k ws)).
    { unfold heads. rewrite Forall_map, Forall_forall. intros x I.
      rewrite Forall_forall in Size. specialize (Size x I).
      rewrite length_firstn. lia. }
    destruct (dispatch_shape _ _ K Lengths) as [Count Width].
    split; [exact Width|]. split.
    + unfold RecordCodec.records. rewrite length_map, length_seq, length_map, Count.
      unfold heads. now rewrite length_map.
    + exact (proj1 (record_capacity q)).
Qed.

(** Apply the extra guard only to a successful low-half scan. Full
    restoration still uses the original bank and the wide decision. *)
Definition guarded enabled ws :=
  let e := exponent (length ws) in
  let '(c,out) := DeferredBank.finish e (DeferredBank.scan e ws) in
  judge c (if c =? 1 then close_low enabled e out else out).

Theorem guarded_bank enabled ws :
  guarded enabled ws = DeferredBank.read_bank ws.
Proof.
  unfold guarded, DeferredBank.read_bank. cbv zeta.
  destruct (DeferredBank.finish _ _) as [c out].
  destruct (c =? 1); [|reflexivity].
  now rewrite !judge_words, low_values.
Qed.

Definition serial enabled input :=
  match front 2 input with
  | Pack (Answer t) =>
      guarded enabled (flat_map RadixSingleton.word (NetWords.words t))
  | _ => false
  end.

Theorem accepts enabled input :
  serial enabled input = true <->
  exists ws, concat ws = input /\
    Forall (fun w : list bool => length w = NetBits.width 2 (length ws)) ws /\
    accepts_words false (map number ws).
Proof.
  rewrite <- DeferredBank.accepts. unfold serial, DeferredBank.serial.
  destruct (front 2 input) as [s t regs | | [ctrl t regs | t]]; try reflexivity.
  now rewrite guarded_bank.
Qed.

Print Assumptions record_capacity.
Print Assumptions dispatch_heads.
Print Assumptions restore_low.
Print Assumptions low_scan.
Print Assumptions direct_bank.
Print Assumptions guarded_bank.
Print Assumptions accepts.
