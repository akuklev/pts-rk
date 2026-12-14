(** Express the input budget in the existing full-source mass and literal
    measures. In particular, no generated typing or equality is measured. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ExplicitSourceRanks ExplicitSourceSize CertificateRankBounds.
From ManuscriptSourceDecoration Require Import SourceCut Coherence TaggedEquality.
From ManuscriptElaborationCost Require Import Weight TaggedPrice SourcePayload.
Import ExplicitSourceRanks.ExplicitSourceRanks ExplicitSourceSize.ExplicitSourceSize.
Ltac local_fields := unfold instance_literals,CertificateRankBounds.maximum in *;cbn [List.fold_right] in *;
 repeat match goal with H:Nat.max _ _<=_ |- _ => apply Nat.max_lub_iff in H as [? ?] end.
Theorem typing_span n G t T (p:@E.typ n G t T) : forall r,typing_literals p<=r ->
 span (tag p)<=(32+2*r)*typing_size p.
Proof.
 induction p;intros r L;cbn [tag span typing_size typing_literals] in *;local_fields;
 try specialize (IHp1 r ltac:(lia));try specialize (IHp2 r ltac:(lia));
 try specialize (IHp3 r ltac:(lia));try specialize (IHp r ltac:(lia));
 unfold local_mass;nia.
Qed.

Definition field_unit r N := (8+(32+2*r)*N)^2.
Lemma field_base r N : 32+2*r<=field_unit r (S N).
Proof. unfold field_unit;cbn [Nat.pow];nia. Qed.
Lemma beta_field_unit r N A P Q : A<=(32+2*r)*N -> P<=(32+2*r)*N ->
 Q<=(32+2*r)*N -> 8+A+P+Q+P*(1+Q)<=field_unit r N.
Proof.
 set (z:=(32+2*r)*N);intros;unfold field_unit;fold z.
 pose proof (Nat.mul_le_mono P z (1+Q) (1+z) ltac:(lia) ltac:(lia)).
 cbn [Nat.pow];nia.
Qed.
Theorem fields_mass n G s t T (e:@E.equal n G s t T) : forall r N,
 equality_literals e<=r -> equality_size e<=N ->
 source_fields e<=equality_size e*field_unit r N.
Proof.
 induction e;intros r N R Sz;destruct N as [|N];
 cbn [equality_size equality_literals source_fields] in *;unfold local_mass in *;try lia;
 local_fields;pose proof (field_base r N) as unit_bound;
 try specialize (IHe1 r (S N) ltac:(lia) ltac:(lia));
 try specialize (IHe2 r (S N) ltac:(lia) ltac:(lia));
 try specialize (IHe r (S N) ltac:(lia) ltac:(lia)).
 - pose proof (typing_span _ _ _ _ t0 r ltac:(lia)). nia.
 - nia.
 - nia.
 - pose proof (typing_span _ _ _ _ t0 r ltac:(lia)) as A0.
   pose proof (typing_span _ _ _ _ t2 r ltac:(lia)) as P0.
   pose proof (typing_span _ _ _ _ t3 r ltac:(lia)) as Q0.
   eapply Nat.le_trans;[apply (beta_field_unit r (S N));nia|nia].
 - nia.
 - nia.
 - nia.
 - nia.
Qed.


Theorem written_tagged_bits n G s t T (e:@E.equal n G s t T)
 L R X Y (p:E.typ L s X) (q:E.typ R t Y) CL CR :
 let N:=equality_size e in let r:=equality_literals e in
 let z:=ceiling (N*field_unit r N) (height e) in
 bits (tagged_equality _ _ _ _ _ e _ _ _ _ p q CL CR)<=1+96*(n+2*z+1)*z.
Proof.
 cbv zeta. eapply Nat.le_trans;[apply source_tagged_bits|].
 pose proof (fields_mass _ _ _ _ _ e _ _ (Nat.le_refl _) (Nat.le_refl _)) as F.
 assert (Z:ceiling (source_fields e) (height e)<=
           ceiling (equality_size e*field_unit (equality_literals e) (equality_size e)) (height e)).
 { unfold ceiling;apply Nat.pow_le_mono_l;lia. }
 nia.
Qed.
Print Assumptions written_tagged_bits.
