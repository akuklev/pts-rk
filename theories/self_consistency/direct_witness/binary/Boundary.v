(** The standard constructor still spells the decoded numbers as unary
    cells. A lower bound on its observation premise for an inhabited query. *)
From Stdlib Require Import Lists.List NArith PArith.Pnat Arith.PeanoNat Lia.
From DirectWitness Require Import Machine Run Graph Observation Size.
From DirectAdmission Require Import Wire.
From DirectBinary Require Import Dictionary Parse Standard Second.
Lemma num_nodes n : Wire.forks(num n)=N.of_nat n.
Proof. induction n;[reflexivity|cbn [Wire.forks num];rewrite IHn;lia]. Qed.
Lemma bytes_input e p w : (N.of_nat p <= Wire.bytes(Run.quote(claim e(input p w)(num 1))))%N.
Proof.
 rewrite Wire.quote_bytes. unfold claim,input; cbn [Wire.forks]; rewrite !num_nodes.
 assert (0<Wire.fork_bytes)%N by (unfold Wire.fork_bytes;lia). nia.
Qed.
Definition bits c := List.length(BC.binary c).
Theorem ground_size e c w : (N.of_nat(2^bits c) <= Wire.bytes(Run.quote(claim e(input (BC.encode c)w)(num 1))))%N.
Proof. eapply N.le_trans;[|apply bytes_input]. pose proof (Size.binary_floor c); unfold bits;lia. Qed.
Theorem identity_bytes e w : (N.of_nat(2^1091) <= Wire.bytes(Run.quote(claim e(input identity_code w)(num 1))))%N.
Proof.
 pose proof (ground_size e (Second.Ck.quote_typing identity) w) as H.
 unfold bits in H;fold Size.digits in H;rewrite Size.identity_digits in H;exact H.
Qed.
Print Assumptions ground_size.
Print Assumptions identity_bytes.
