(** A fixed number of exponentiations pays for serialization at a single hit.
    Both processed children may already have large physical keys. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Bounds.
From PTSrk.SelfConsistency Require Import ReadbackTreeCodeEnvelope.
From ManuscriptPricedSubstitution Require WrittenSize.

Definition bill z := 7024*(1+3*z)*(1+3*z).

Lemma square_room x : 4<=x -> x*x<=2^x.
Proof.
 intros h;induction h.
 - change (16<=16);lia.
 - rewrite Nat.pow_succ_r';nia.
Qed.
Lemma grows z h : Bounds.tower h z <= Bounds.tower (S h) z.
Proof.
 cbn [Bounds.tower];apply Nat.lt_le_incl,Nat.pow_gt_lin_r;lia.
Qed.
Lemma ascending z a b : a<=b -> Bounds.tower a z<=Bounds.tower b z.
Proof. induction 1;[lia|eapply Nat.le_trans;[exact IHle|apply grows]]. Qed.
Lemma base z : 7024<=Bounds.tower 5 z.
Proof.
 eapply Nat.le_trans;[|apply (Bounds.tower_monotone 5 0 z);lia].
 change (7024<=2^16);apply Nat.leb_le;reflexivity.
Qed.
Local Lemma multiply z h a b : 5<=h -> a<=Bounds.tower h z -> b<=Bounds.tower h z ->
 a*b<=Bounds.tower (S h) z.
Proof.
 intros H A B;eapply Nat.le_trans;[apply Nat.mul_le_mono;[exact A|exact B]|].
 apply square_room;eapply Nat.le_trans;[|exact(ascending z _ _ H)];eapply Nat.le_trans;[|exact(base z)];apply Nat.leb_le;reflexivity.
Qed.
Local Lemma plus z h a b : 5<=h -> a<=Bounds.tower h z -> b<=Bounds.tower h z ->
 a+b<=Bounds.tower (S h) z.
Proof.
 intros H A B;assert (low:4<=Bounds.tower h z) by (eapply Nat.le_trans;[|exact(ascending z _ _ H)];eapply Nat.le_trans;[|exact(base z)];apply Nat.leb_le;reflexivity).
 eapply Nat.le_trans with(m:=Bounds.tower h z*Bounds.tower h z);[nia|apply square_room;lia].
Qed.
Local Lemma constant z h a : 5<=h -> a<=7024 -> a<=Bounds.tower h z.
Proof. intros h1 h2;eapply Nat.le_trans;[exact h2|];eapply Nat.le_trans;[apply base|apply ascending;exact h1]. Qed.

Theorem key_room n z : n<=z -> WrittenSize.limit n (bill z)<=Bounds.tower 18 z.
Proof.
 intro H;set(T:=fun h=>Bounds.tower h z).
 assert (Z:z<=T 5) by exact(ascending z 0 5 ltac:(lia)).
 assert (A:3*z<=T 6) by (apply multiply;[lia|apply constant;[lia|apply Nat.leb_le;reflexivity]|exact Z]).
 assert (B:1+3*z<=T 7) by (apply plus;[lia|apply constant;[lia|apply Nat.leb_le;reflexivity]|exact A]).
 assert (M:bill z<=T 9).
 { unfold bill;apply multiply;[lia|apply multiply;[lia|apply constant;[lia|apply Nat.leb_le;reflexivity]|exact B]|].
   eapply Nat.le_trans;[exact B|apply grows]. }
 assert (D:n+bill z<=T 10).
 { apply plus;[lia|eapply Nat.le_trans;[exact H|exact(ascending z 0 9 ltac:(lia))]|exact M]. }
 assert (U:WrittenSize.unit(n+bill z)<=T 13).
 { unfold WrittenSize.unit;apply multiply;[lia|apply constant;[lia|apply Nat.leb_le;reflexivity]|].
   apply plus;[lia|apply multiply;[lia|apply constant;[lia|apply Nat.leb_le;reflexivity]|exact D]|apply constant;[lia|apply Nat.leb_le;reflexivity]]. }
 assert (S0:WrittenSize.unit(n+bill z)*bill z<=T 14).
 { apply multiply;[lia|exact U|eapply Nat.le_trans;[exact M|apply ascending;lia]]. }
 unfold WrittenSize.limit,ReadbackTreeCodeEnvelope.envelope,ReadbackTreeCodeEnvelope.exponent.
 set(s:=WrittenSize.unit(n+bill z)*bill z) in *.
 replace (4^s) with (2^(2*s)) by (rewrite Nat.pow_mul_r;reflexivity).
 apply Nat.pow_le_mono_r;[lia|]. apply (multiply z 16);[lia|apply constant;[lia|apply Nat.leb_le;reflexivity]|].
 apply Nat.pow_le_mono_r;[lia|]. apply (multiply z 14);[lia|apply constant;[lia|apply Nat.leb_le;reflexivity]|exact S0].
Qed.
Print Assumptions key_room.
