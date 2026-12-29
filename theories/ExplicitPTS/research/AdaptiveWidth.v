From Stdlib Require Import Arith.PeanoNat Lists.List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd.
From PTSrk.ExplicitPTS Require NetALU.
From PTSrk.ExplicitPTS.research Require Import RadixSerial RadixSingleton.
Import ListNotations.

(** All bit lists are little endian. Only a zero high half can be discarded. *)
Definition fits e (w : list bool) := forallb negb (skipn e w).
Definition extra e := if Nat.even e then [false] else [].
Definition shorten e w := firstn e w ++ extra e.
Definition narrow_width e := e + length (extra e).

Lemma clear_number bs : forallb negb bs = true -> number bs = 0.
Proof.
  induction bs as [|[|] tl IH]; cbn; [reflexivity|discriminate|].
  intro H. now rewrite (IH H).
Qed.

Lemma preserve e w : fits e w = true -> number (shorten e w) = number w.
Proof.
  intro H. unfold shorten. rewrite NetALU.number_app.
  assert (E : number (extra e) = 0) by (unfold extra; destruct (Nat.even e); reflexivity).
  rewrite E, Nat.mul_0_r, Nat.add_0_r.
  pose proof (NetALU.number_app (firstn e w) (skipn e w)) as L.
  rewrite firstn_skipn, (clear_number _ H), Nat.mul_0_r, Nat.add_0_r in L.
  symmetry. exact L.
Qed.

Lemma preserve_bank e ws :
  forallb (fits e) ws = true ->
  map number (map (shorten e) ws) = map number ws.
Proof.
  induction ws as [|w ws IH]; [reflexivity|].
  cbn [map forallb]. rewrite andb_true_iff. intros [W T].
  rewrite (preserve _ _ W), (IH T). reflexivity.
Qed.

Lemma word_width e w : length w = 2*e ->
  length (shorten e w) = narrow_width e.
Proof.
  intro W. unfold shorten, narrow_width. rewrite length_app, length_firstn.
  rewrite Nat.min_l by lia. reflexivity.
Qed.

Lemma odd_width e : Nat.odd (narrow_width e) = true.
Proof.
  unfold narrow_width, extra. destruct (Nat.even e) eqn:E.
  - cbn [length]. rewrite Nat.add_1_r, Nat.odd_succ. exact E.
  - cbn [length]. rewrite Nat.add_0_r, <- Nat.negb_even, E. reflexivity.
Qed.

(** The catalog can be given a larger bound Q in the proof. The actual
    number of words, all offsets and the shape of the input bank stay fixed. *)
Definition catalog_bound q :=
  if Nat.even (exponent q) then 2^(exponent q)-1 else q.

Theorem capacity q :
  let Q := catalog_bound q in let k := narrow_width (exponent q) in
  q <= Q /\ Q <= 2*q+1 /\ Q < 2^k /\ NetBits.width 1 Q = k.
Proof.
  pose proof (ex_bound q) as [L U].
  assert (P : 0 < exponent q) by (unfold exponent; apply Nat.log2_up_pos; lia).
  unfold catalog_bound, narrow_width, extra, NetBits.width.
  destruct (Nat.even (exponent q)); cbn [length]; cbv zeta.
  - assert (B : 2^exponent q = 2*2^Nat.pred (exponent q)).
    { rewrite <- Nat.pow_succ_r'. f_equal. lia. }
    assert (K : exponent (2^exponent q-1) = S (exponent q)).
    { unfold exponent at 1. replace (2^exponent q-1+2) with (S (2^exponent q)) by lia.
      apply Nat.log2_up_succ_pow2. lia. }
    rewrite K, (Nat.add_1_r (exponent q)), Nat.pow_succ_r'. lia.
  - rewrite Nat.add_0_r. lia.
Qed.

Definition judge c ws :=
  let '(mode, result) := dispatch ws in
  check_fixed_bank mode c (map number result).

Lemma judge_words c ws : judge c ws = check_fixed_bank false 2 (map number ws).
Proof.
  unfold judge. pose proof (dispatch_words ws) as D.
  destruct (dispatch ws) as [mode result].
  rewrite check_fixed_bank_agrees. rewrite check_fixed_bank_agrees in D. exact D.
Qed.

Definition adaptive ws :=
  let e := exponent (length ws) in
  if forallb (fits e) ws then judge 1 (map (shorten e) ws) else judge 2 ws.

Theorem adaptive_bank ws :
  adaptive ws = check_fixed_bank false 2 (map number ws).
Proof.
  unfold adaptive. cbv zeta. destruct (forallb _ ws) eqn:E.
  - rewrite judge_words, (preserve_bank _ _ E). reflexivity.
  - apply judge_words.
Qed.

Definition adaptive_serial input :=
  match front 2 input with
  | Pack (Answer t) => adaptive (flat_map RadixSingleton.word (NetWords.words t))
  | _ => false
  end.

Theorem serial_verdict input :
  adaptive_serial input = RadixSerial.decide false 2 input.
Proof.
  unfold adaptive_serial, RadixSerial.decide.
  destruct (front 2 input) as [s t regs | | [ctrl t regs | t]]; try reflexivity.
  rewrite adaptive_bank, decode_words. reflexivity.
Qed.

Print Assumptions word_width.
Print Assumptions odd_width.
Print Assumptions capacity.
Print Assumptions serial_verdict.

(** The criterion is the ordinary checked-file predicate applied to the
    original serial input. It includes the external length and width checks. *)
Theorem serial_exact input :
  adaptive_serial input = true <->
  exists ws, concat ws = input /\
    Forall (fun w : list bool => length w = NetBits.width 2 (length ws)) ws /\
    accepts_words false (map number ws).
Proof.
  rewrite serial_verdict. apply serial_decision. lia.
Qed.

Print Assumptions serial_exact.
