(** The standard-input constructor currently expands numbers in unary.
    Quantify this cost from the original binary identity derivation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ProofBinaryCodec ExplicitProofChecker.
From DirectWitness Require Import Observation Machine.
Module Binary := ProofBinaryCodec.ProofBinaryCodec.
Definition digits := List.length (Binary.binary (ExplicitProofChecker.quote_typing identity)).
Lemma binary_floor c : 2^(List.length (Binary.binary c)) <= Binary.encode c.
Proof.
 pose proof (Binary.encoded_lower c) as H.
 rewrite (Binary.encoded_bitlength c) in H.
 now rewrite Nat.sub_1_r in H.
Qed.
Definition identity_floor : 2^digits <= identity_code :=
 binary_floor (ExplicitProofChecker.quote_typing identity).
Lemma input_depth k p : k<=p -> k<=count (num p).
Proof. rewrite count_num; trivial. Qed.
Definition standard_input_depth : 2^digits <= count (num identity_code) :=
 input_depth _ _ identity_floor.
Example identity_digits : digits = 1091. Proof. vm_compute; reflexivity. Qed.
Print Assumptions standard_input_depth.
