(** Square the price at each old proof node. The extra exponent needed by
    a square is additive in the old proof depth. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Bounds.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes CertificateSerialization ReadbackTreeCodeEnvelope.
From ManuscriptElaborationCost Require Import Weight.
From ManuscriptPricedSubstitution Require Window WrittenSize.

Definition ceiling m := 2^(9*4^m).
Lemma first : ceiling 0=512.
Proof. reflexivity. Qed.
Lemma next m : ceiling (S m) = (ceiling m)^4.
Proof.
 unfold ceiling;rewrite (Nat.pow_succ_r' 4 m).
 replace (9*(4*4^m)) with ((9*4^m)*4) by lia.
 apply Nat.pow_mul_r.
Qed.
Lemma ceiling_mono m n : m<=n -> ceiling m<=ceiling n.
Proof. intro H;unfold ceiling;apply Nat.pow_le_mono_r;[lia|];apply Nat.mul_le_mono_l,Nat.pow_le_mono_r;lia. Qed.
Lemma covers m : S m<=ceiling m.
Proof.
 assert(h:m<4^m) by (apply Nat.pow_gt_lin_r;lia).
 assert(h':9*4^m<2^(9*4^m)) by (apply Nat.pow_gt_lin_r;lia).
 unfold ceiling;lia.
Qed.
Lemma quadratic m l r : l<=ceiling m -> r<=ceiling m ->
 8192*(1+S m+l+r)*(1+S m+l+r)<=ceiling (S m).
Proof.
 intros hl hr;rewrite next;set(c:=ceiling m) in *.
 assert(big:512<=c) by (rewrite <-first;apply ceiling_mono;lia).
 assert(depth:S m<=c) by apply covers.
 assert(sum:1+S m+l+r<=4*c) by lia.
 eapply Nat.le_trans with(m:=8192*(4*c)*(4*c)).
 { apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l|];exact sum. }
 assert (price:8192*4*4<=c*c).
 { change (256*512<=c*c);apply Nat.mul_le_mono;lia. }
 replace (8192*(4*c)*(4*c)) with ((8192*4*4)*(c*c)) by nia.
 replace (c^4) with ((c*c)*(c*c)) by (cbn [Nat.pow];nia).
 apply Nat.mul_le_mono_r;exact price.
Qed.

Lemma height z : ceiling z<=Bounds.tower 9 z.
Proof.
 pose proof(Window.base z) as big.
 assert(c:9<=Bounds.tower 5 z) by (eapply Nat.le_trans;[|exact big];apply Nat.leb_le;reflexivity).
 assert(Z:z<=Bounds.tower 5 z) by exact(Window.ascending z 0 5 ltac:(lia)).
 assert(A:2*z<=Bounds.tower 6 z).
 { eapply Nat.le_trans;[|apply Window.square_room;exact(Nat.le_trans 4 9 _ ltac:(lia) c)].
   apply Nat.mul_le_mono;[exact(Nat.le_trans 2 9 _ ltac:(lia) c)|exact Z]. }
 assert(B:4^z<=Bounds.tower 7 z).
 { change ((2^2)^z<=2^(Bounds.tower 6 z));rewrite <-Nat.pow_mul_r;apply Nat.pow_le_mono_r;lia. }
 assert(C:9<=Bounds.tower 7 z) by (eapply Nat.le_trans;[exact c|apply Window.ascending;lia]).
 unfold ceiling;apply Nat.pow_le_mono_r;[lia|].
 eapply Nat.le_trans;[|apply Window.square_room;exact(Nat.le_trans 4 9 _ ltac:(lia) C)].
 apply Nat.mul_le_mono;[exact C|exact B].
Qed.

Lemma compose a b z : Bounds.tower a (Bounds.tower b z)=Bounds.tower(a+b) z.
Proof. induction a;cbn [Nat.add Bounds.tower];congruence. Qed.
Lemma bill_covers v : v<=Window.bill v.
Proof. unfold Window.bill.
 eapply Nat.le_trans with(m:=1*(1+3*v));[lia|].
 apply Nat.mul_le_mono_r.
 apply Nat.le_trans with(m:=1*(1+3*v));[lia|].
 apply Nat.mul_le_mono_r;apply Nat.leb_le;reflexivity.
Qed.
Lemma slot n z m : n<=z -> m<=ceiling z ->
 WrittenSize.limit n (Window.bill (Bounds.tower 9 z))<=Bounds.tower 27 z /\
 m<=Window.bill (Bounds.tower 9 z).
Proof.
 intros N M;split.
 - change (WrittenSize.limit n (Window.bill (Bounds.tower 9 z))<=Bounds.tower (18+9) z).
   rewrite <-(compose 18 9 z);apply Window.key_room.
   eapply Nat.le_trans;[exact N|exact(Window.ascending z 0 9 ltac:(lia))].
 - eapply Nat.le_trans;[exact M|];eapply Nat.le_trans;[apply height|apply bill_covers].
Qed.
Theorem edge_key n s t (e:@equation n s t) m : cost e<=m ->
 ArithmeticTreeCodes.encode(encode_equality(proj1_sig e))<WrittenSize.limit n m.
Proof.
 intro H;apply ReadbackTreeCodeEnvelope.tree_bound.
 eapply Nat.le_trans;[apply (WrittenSize.equality_size _ _ _ e (n+m));lia|];apply Nat.mul_le_mono_l;exact H.
Qed.
Print Assumptions quadratic.
Print Assumptions slot.
