(** Random replacement in the original Hw low-digit-first representation. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Lia.
From Hw Require BitAccess.
Import ListNotations.
Definition power k := N.to_nat (BitAccess.pow2 k).
Definition digit w c j := N.to_nat (BitAccess.field_at w (N.of_nat c) j).
Definition fee w s := Nat.pred (power (w*s)).
Lemma power_value k : power k = 2^k.
Proof. unfold power,BitAccess.pow2. now rewrite N2Nat.inj_pow,Nat2N.id. Qed.
Lemma power_pos k : 0 < power k.
Proof. rewrite power_value;pose proof (Nat.pow_nonzero 2 k ltac:(lia));lia. Qed.
Lemma arithmetic w c j : digit w c j = (c / power (w*j)) mod power w.
Proof. unfold digit,power. now rewrite BitAccess.field_at_arithmetic,N2Nat.inj_mod,N2Nat.inj_div,Nat2N.id. Qed.
Lemma digit_small w c j : digit w c j < power w.
Proof. rewrite arithmetic. apply Nat.mod_upper_bound;pose proof(power_pos w);lia. Qed.

Definition replaced w c i x j := if j =? i then x else digit w c j.
Definition digits w s c i x := map (fun j=>N.of_nat(replaced w c i x j)) (seq 0 s).
Definition reset w s c i x := N.to_nat (BitAccess.pack_fields w (digits w s c i x)).
Lemma bounded_digits w s c i x (small:x<power w) :
 BitAccess.digits_bounded (BitAccess.field_base w) (digits w s c i x).
Proof.
  apply Forall_forall. intros d inside. apply in_map_iff in inside as [j [<- _]].
  unfold replaced. destruct (j=?i);unfold power, BitAccess.field_base in *;
    [lia|pose proof(digit_small w c j);unfold power in *;lia].
Qed.
Theorem cost w s c i x (small:x<power w) : reset w s c i x <= fee w s.
Proof.
  pose proof(BitAccess.pack_fields_bound w (bounded_digits w s c i x small)) as fit.
  assert(size:length(digits w s c i x)=s) by (unfold digits;now rewrite length_map,length_seq).
  rewrite size in fit. unfold reset,fee,power. lia.
Qed.
Theorem readback w s c i x j (small:x<power w)(live:j<s) :
 digit w (reset w s c i x) j = replaced w c i x j.
Proof.
  unfold digit at 1; unfold reset. rewrite N2Nat.id,BitAccess.field_at_pack by apply bounded_digits,small.
  unfold digits.
  rewrite (nth_indep _ _ (N.of_nat(replaced w c i x 0))) by (rewrite length_map,length_seq;lia).
  rewrite (map_nth (fun h=>N.of_nat(replaced w c i x h)) (seq 0 s) 0 j). rewrite seq_nth by assumption. now rewrite Nat2N.id.
Qed.
Print Assumptions cost.
Print Assumptions readback.
