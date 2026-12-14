(** The outer judgment, rule and child-list pairs in an original certificate
    pay for a fourth power of any immediate premise. Both judgment forms use
    the same physical node. *)
From Stdlib Require Import List Lia Arith.PeanoNat Ring.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes ExplicitProofChecker ExplicitRuleCodes.
From ManuscriptSourceDecoration Require Import SourceCut.
From ManuscriptFormationDepth Require Import Transform.
Import ListNotations StructuralCodes.
Local Abbreviation enc:=ArithmeticTreeCodes.encode.
Definition ceiling x:=(4+x)^4.
Definition maximum (xs:list code):=fold_right Nat.max 0(map enc xs).
Lemma children_paid xs x (occurs:In x xs):enc x<=maximum xs.
Proof. induction xs as [|t rest ih];[contradiction|]. destruct occurs as [<-|h];cbn[maximum map fold_right];[apply Nat.le_max_l|exact(Nat.le_trans _ _ _ (ih h)(Nat.le_max_r _ _))]. Qed.
Lemma pair_slack a b:4+Nat.max a b<=ArithmeticTreeCodes.pair a b.
Proof. unfold ArithmeticTreeCodes.pair;destruct(Nat.max_spec a b)as [[? ->]|[? ->]];nia. Qed.
Lemma list_slack x xs:4+maximum(x::xs)<=enc(ExplicitRuleCodes.encode_list(x::xs)).
Proof.
 induction xs as [|y ys ih]in x|-*;cbn[ExplicitRuleCodes.encode_list enc].
 - change(4+Nat.max(enc x)0<=ArithmeticTreeCodes.pair(enc x)(enc(Atom GEmpty)));rewrite Nat.max_0_r;pose proof(pair_slack(enc x)(enc(Atom GEmpty)));lia.
 - pose proof(ih y);pose proof(pair_slack(enc x)(enc(ExplicitRuleCodes.encode_list(y::ys)))).
   change(4+Nat.max(enc x)(maximum(y::ys))<=ArithmeticTreeCodes.pair(enc x)(enc(ExplicitRuleCodes.encode_list(y::ys)))).
   lia.
Qed.
Lemma room r xs:ceiling(maximum xs)<=enc(ExplicitProofChecker.node r xs).
Proof.
 assert(L:4+maximum xs<=enc(ExplicitRuleCodes.encode_list xs)).
 { destruct xs as [|x xs];[vm_compute;lia|apply list_slack]. }
 pose(y:=enc(ExplicitRuleCodes.encode_list xs)).
 pose(b:=4+maximum xs).
 pose(r0:=enc(ExplicitRuleCodes.encode_instance r)).
 assert(H:b*b<=ArithmeticTreeCodes.pair r0 y).
 { unfold ArithmeticTreeCodes.pair;assert(I:b<=r0+y)by(unfold b,y;lia).
   pose proof(Nat.mul_le_mono _ _ _ _ I I);lia. }
 unfold ExplicitProofChecker.node;cbn[enc].
 change(b^4<=ArithmeticTreeCodes.pair (enc(ExplicitRuleCodes.encode_judgment(ExplicitRuleCodes.conclusion r)))(ArithmeticTreeCodes.pair r0 y)).
 set(k:=ArithmeticTreeCodes.pair r0 y)in *.
 unfold ArithmeticTreeCodes.pair at 1.
 set(j:=enc(ExplicitRuleCodes.encode_judgment(ExplicitRuleCodes.conclusion r))).
 assert(I:b*b<=j+k)by lia. replace (b^4) with ((b*b)*(b*b)) by (cbn [Nat.pow]; now rewrite Nat.mul_1_r, !Nat.mul_assoc).
 eapply Nat.le_trans;[exact(Nat.mul_le_mono _ _ _ _ I I)|].
 change((j+k)*(j+k)<=32+(j+k)*(j+k)+j);lia.
Qed.
Lemma slack x : S x <= ceiling x.
Proof. unfold ceiling. change(S x <= (4+x)*((4+x)*((4+x)*((4+x)*1)))). nia. Qed.
Lemma child r xs x (h:In x xs):enc x<enc(ExplicitProofChecker.node r xs).
Proof. pose proof(children_paid _ _ h);pose proof(room r xs);pose proof(slack(maximum xs));lia. Qed.
Local Opaque enc ExplicitProofChecker.node maximum.
Theorem input:
 (forall n G(p:@E.wf n G),hw p<=enc(ExplicitProofChecker.quote_context p)) /\
 (forall n G t T(p:@E.typ n G t T),ht p<=enc(ExplicitProofChecker.quote_typing p)) /\
 (forall n G t u T(p:@E.equal n G t u T),he p<=enc(ExplicitProofChecker.quote_equality p)).
Proof.
 apply E.certificate_induction;intros;cbn[ht hw he ExplicitProofChecker.quote_context ExplicitProofChecker.quote_typing ExplicitProofChecker.quote_equality].
 all:lazymatch goal with |- _<=enc(ExplicitProofChecker.node ?r ?xs)=>
   pose proof(room r xs)as room0;pose proof(slack(maximum xs))as pad;
   repeat match goal with
   |h:?a<=enc ?p |- _=>let fee:=fresh in
     let occ:=constr:(ltac:(simpl;tauto):In p xs)in
     pose proof(Nat.le_trans _ _ _ h(children_paid _ _ occ))as fee;clear h
   end;nia end.
Qed.
