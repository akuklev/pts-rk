(** Transport a supplied graph-observation witness across an equality in
    the original binary sixteen-rule checker. Every size parameter below
    comes from the accepted binary input, the initial token or its witness. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec
  ExplicitJudgments ExplicitRuleCodes ExplicitProofChecker ExplicitProofReconstruction
  ExplicitSourceRoundtrip ExplicitSourceSize ExplicitConversionBounds
  ExplicitBinaryProofs CertificateEqualityOperations CertificateConversionBounds
  NormalizedHornUniverse.
From PTSrk.FiniteObservations Require Import FiniteObservations ObservationChecker CheckedEquality.

Definition numeric_check selected {n} (M : Term nat n) E t p :=
  match ProofBinaryCodec.decode p with
  | Some d => ObservationChecker.check selected M E t d
  | None => None
  end.

Definition output_bound p input t :=
  let L := ProofBinaryCodec.bitlength p in
  let s := ProofBinaryCodec.bitlength input in
  let k := (mass t + 2*s)*s in
  2 ^ (6*(8*k)^(2^L)+1).

Theorem source_transport {n} (G : Context.Ctx nat n) M N A p c selected E t input k :
  ProofBinaryCodec.decode p = Some c -> ExplicitBinaryProofs.proof_check p = true ->
  ExplicitProofChecker.claim c = ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.EqualityJudgment G M N A) ->
  numeric_check selected M E t input = Some k ->
  exists output j, output < output_bound p input t /\ numeric_check selected N E t output = Some j.
Proof.
  intros Pc Hp Claim I.
  unfold ExplicitBinaryProofs.proof_check in Hp; rewrite Pc in Hp.
  set (r := ExplicitProofReconstruction.recover_tree (code_size c) c Hp).
  set (d := ExplicitProofReconstruction.recover_claim _ _ r Claim).
  assert (Quote : ExplicitProofChecker.quote_equality d = c).
  { change (ExplicitSourceRoundtrip.quote_derivation _ d = c); unfold d.
    rewrite ExplicitSourceRoundtrip.claim_quote; apply ExplicitSourceRoundtrip.reconstruction_quote. }
  pose proof (ExplicitConversionBounds.compilation_rounds _ _ _ _ _ d) as R.
  pose proof (proj2 (proj2 ExplicitSourceSize.quoted_size) _ _ _ _ _ d) as S.
  rewrite Quote in S. destruct (CertificateEqualityOperations.compile_equality_witnessed _ _ _ _ _ d)
    as [C [Left Right]].
  destruct (checked_equality selected _ C) as [Forward _]. rewrite Left,Right in Forward.
  unfold numeric_check in I; destruct (ProofBinaryCodec.decode input) as [di|] eqn:Di; try discriminate.
  set (P := fun (i : Fin n) q h => E i q = true /\ h = mass q).
  assert (Ref : reflects P E) by (intros i q h; reflexivity).
  assert (Fund : funded P) by (intros i q h [_ ->]; reflexivity).
  destruct (Forward _ _ _ Fund (read_observation _ _ _ _ _ _ _ Ref I)) as [j [J B]].
  destruct (write_observation _ _ _ _ _ _ Ref J) as [out [W Wsize]].
  pose proof (written_price _ _ _ _ _ _ I _ (Nat.le_refl _)) as Kin.
  pose proof (ProofBinaryCodec.decoded_size _ _ Di) as Din.
  pose proof (ProofBinaryCodec.decoded_size _ _ Pc) as Dsrc.
  pose proof (observation_funded _ _ _ _ _ Fund (read_observation _ _ _ _ _ _ _ Ref I)).
  pose proof (mass_positive t).
  exists (ProofBinaryCodec.encode out),j; split.
  - eapply Nat.lt_le_trans; [apply NormalizedHornUniverse.binary_upper|].
    unfold output_bound; apply Nat.pow_le_mono_r; [lia|].
    apply Nat.add_le_mono_r, Nat.mul_le_mono_l.
    eapply Nat.le_trans; [|eapply Nat.le_trans; [exact B|]]; [lia|].
    apply Nat.pow_le_mono; [nia| |]; try nia.
    apply Nat.pow_le_mono_r; lia.
  - unfold numeric_check; now rewrite ProofBinaryCodec.roundtrip.
Qed.

Print Assumptions source_transport.

Fixpoint find_below (test : nat -> bool) (limit : nat) : option nat :=
  match limit with
  | 0 => None
  | S k => if test k then Some k else find_below test k
  end.

Lemma find_witness test limit :
  (exists x, x < limit /\ test x = true) ->
  exists x, find_below test limit = Some x /\ x < limit /\ test x = true.
Proof.
  induction limit as [|k IH]; intros [x [Lt X]]; [lia|].
  cbn [find_below]; destruct (test k) eqn:T; [exists k; auto with arith|].
  assert (x < k) by (destruct (Nat.eq_dec x k); [congruence|lia]).
  destruct (IH ltac:(exists x; auto)) as [y [Y [Ly Ty]]]; exists y; auto with arith.
Qed.

Definition transport_witness {n} selected (N : Term nat n) E t p input :=
  find_below (fun v => match numeric_check selected N E t v with
    | Some _ => true | None => false end) (output_bound p input t).

Theorem transport_witness_checked {n} (G : Context.Ctx nat n) M N A p c selected E t input k :
  ProofBinaryCodec.decode p = Some c -> ExplicitBinaryProofs.proof_check p = true ->
  ExplicitProofChecker.claim c = ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.EqualityJudgment G M N A) ->
  numeric_check selected M E t input = Some k ->
  exists out j, transport_witness selected N E t p input = Some out /\
    out < output_bound p input t /\ numeric_check selected N E t out = Some j.
Proof.
  intros Pc Hp Claim I.
  destruct (source_transport G M N A p c selected E t input k Pc Hp Claim I)
    as [w [j [L V]]].
  unfold transport_witness.
  destruct (find_witness (fun v => match numeric_check selected N E t v with
    | Some _ => true | None => false end) (output_bound p input t))
    as [out [O [Lo Accept]]]; [exists w; split; [exact L|now rewrite V]|].
  destruct (numeric_check selected N E t out) as [h|] eqn:Out; [exists out,h; auto|discriminate].
Qed.
Print Assumptions transport_witness_checked.
