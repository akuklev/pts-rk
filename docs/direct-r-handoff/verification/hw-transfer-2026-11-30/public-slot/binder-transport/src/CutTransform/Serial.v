From Stdlib Require Import Arith.PeanoNat PArith.Pnat NArith.Nnat NArith.NArith Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes ProofBinaryCodec.
From CutTransform Require Import FastCode.
Module Serial.
Import FastCode.UCode.
Definition serial h:=2^(32*4^h).
Lemma mono h k:h<=k->serial h<=serial k.
Proof. intro hh;unfold serial;apply Nat.pow_le_mono_r;[lia|apply Nat.mul_le_mono_l,Nat.pow_le_mono_r;lia]. Qed.
Lemma next h:serial (S h)=serial h ^ 4.
Proof. unfold serial;rewrite (Nat.pow_succ_r' 4 h),<-Nat.pow_mul_r;f_equal;lia. Qed.
Lemma large h:4<=serial h.
Proof. apply Nat.le_trans with (m:=2^2);[cbn;lia|unfold serial;apply Nat.pow_le_mono_r;[lia|pose proof (Nat.pow_nonzero 4 h ltac:(lia));lia]]. Qed.
Lemma pair_le x y b:x<=b->y<=b->4<=b->ArithmeticTreeCodes.pair x y<=b^4.
Proof.
 intros hx hy h;unfold ArithmeticTreeCodes.pair.
 assert (hxy:(x+y)*(x+y)<=(b+b)*(b+b)) by (apply Nat.mul_le_mono;lia).
 change (32+(x+y)*(x+y)+x<=b*(b*(b*(b*1)))).
 assert (4*b*b<=b*b*b) by nia.
 assert (16*b*b<=b*b*b*b) by nia.
 nia.
Qed.
Theorem raw c:ArithmeticTreeCodes.encode c<=serial (d c).
Proof. induction c as [tag|a I b J].
 - change (ArithmeticTreeCodes.tag_number tag<=serial 0);pose proof (ArithmeticTreeCodes.tag_bound tag).
   apply Nat.le_trans with (m:=2^5);[change (ArithmeticTreeCodes.tag_number tag<=32);lia|unfold serial;apply Nat.pow_le_mono_r;cbn;lia].
 - cbn [d ArithmeticTreeCodes.encode];rewrite next. apply pair_le;[eapply Nat.le_trans;[exact I|apply mono,Nat.le_max_l]|eapply Nat.le_trans;[exact J|apply mono,Nat.le_max_r]|apply large].
Qed.
Lemma count c:code_size c<2^(S (d c)).
Proof. induction c as [t|a I b J];[cbn;lia|]. cbn [code_size d].
 pose proof (Nat.pow_le_mono_r 2 (S (d a)) (S (Nat.max (d a) (d b))) ltac:(lia) ltac:(lia)).
 pose proof (Nat.pow_le_mono_r 2 (S (d b)) (S (Nat.max (d a) (d b))) ltac:(lia) ltac:(lia)).
 rewrite (Nat.pow_succ_r' 2 (S _));lia.
Qed.
Import ProofBinaryCodec.ProofBinaryCodec.
(* The number_upper argument of ProofBinaryExecution, isolated from its execution dependencies. *)
Lemma positive_upper p:Pos.to_nat p<2^(positive_length p).
Proof. induction p;cbn [positive_length];rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;cbn [Nat.pow];lia. Qed.
Theorem number_upper p:p<2^(bitlength p).
Proof.
 unfold bitlength;pose proof(Nat2N.id p)as H;destruct(N.of_nat p)as[|q];cbn [N.to_nat] in H.
 - subst p;cbn;lia.
 - rewrite <-H;apply positive_upper.
Qed.
Theorem binary c:ProofBinaryCodec.encode c<=serial (d c).
Proof.
 eapply Nat.le_trans;[apply Nat.lt_le_incl,number_upper|].
 unfold serial;apply Nat.pow_le_mono_r;[lia|].
 pose proof (proj2 (ProofBinaryCodec.encoded_size c)).
 pose proof (count c). rewrite Nat.pow_succ_r' in H0.
 pose proof (Nat.pow_le_mono_l 2 4 (d c) ltac:(lia)).
 pose proof (Nat.pow_nonzero 4 (d c) ltac:(lia));lia.
Qed.
End Serial.
Print Assumptions Serial.raw.
Print Assumptions Serial.binary.
