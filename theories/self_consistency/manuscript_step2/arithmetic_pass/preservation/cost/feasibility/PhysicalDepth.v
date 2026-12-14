(** Pair depth controls the actual polynomial tree number.  A de Bruijn
    shift can add at most one binary digit, uniformly under all binders. *)
From Stdlib Require Import List Lia NArith Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateSerialization CertificateRenaming
 CertificateEqualityOperations ArithmeticTreeCodes.
Import StructuralCodes NativeProofCodes.NativeProofCodes ArithmeticTreeCodes.ArithmeticTreeCodes.
Fixpoint depth (c:code):nat:=match c with Atom _=>0 |Pair a b=>S(Nat.max(depth a)(depth b)) end.
Definition term_depth {n}(t:Term nat n):=depth(encode_term t).
Definition step_depth {n}(p:StepCode n):=depth(encode_step p).
Definition eq_depth {n}(e:EqualityCode n):=depth(encode_equality e).
Definition Q h:=2^(2^h).
Lemma Qmono a b:a<=b->Q a<=Q b.
Proof. unfold Q;intro h;apply Nat.pow_le_mono_r;[lia|apply Nat.pow_le_mono_r;lia]. Qed.
Lemma Qnext a:Q(S a)=Q a*Q a.
Proof. unfold Q;replace (2^S a) with (2^a+2^a) by (rewrite Nat.pow_succ_r by lia;lia);apply Nat.pow_add_r. Qed.
Lemma Qstrict a b:a<b->Q a<Q b.
Proof. unfold Q;intro h;apply Nat.pow_lt_mono_r;[lia|apply Nat.pow_lt_mono_r;lia]. Qed.
Lemma Qbase h:32<=Q(3+h).
Proof. apply Nat.le_trans with(Q 3);[change (32<=256);lia|apply Qmono;lia]. Qed.
Lemma fourth a b x:32<=x->a<=x->b<=x->pair a b<=(x*x)*(x*x).
Proof. unfold pair;intros hx ha hb.
 assert (p:(a+b)*(a+b)<=(x+x)*(x+x)) by (apply Nat.mul_le_mono;lia).
 assert (cube:6*x<=x*x) by (apply Nat.mul_le_mono_r;lia).
 assert (big:6*(x*x)<=(x*x)*(x*x)) by (apply Nat.mul_le_mono_r;nia).
 nia. Qed.
Lemma upper c:encode c<=Q(3+2*depth c).
Proof. induction c as [tag|a ia b ib].
 - pose proof(tag_bound tag);change(tag_number tag<=256);lia.
 - set(h:=3+2*Nat.max(depth a)(depth b)).
   change(pair(encode a)(encode b)<=Q(3+2*S(Nat.max(depth a)(depth b)))).
   replace (3+2*S(Nat.max(depth a)(depth b))) with (S(S h)) by(unfold h;lia).
   rewrite !Qnext;apply fourth;[apply Qbase|eapply Nat.le_trans;[exact ia|apply Qmono;unfold h;lia]|
   eapply Nat.le_trans;[exact ib|apply Qmono;unfold h;lia]].
Qed.
Lemma lower c:0<depth c->Q(depth c)<=encode c.
Proof. induction c as [tag|a ia b ib];[cbn;lia|].
 change(0<S(Nat.max(depth a)(depth b))->Q(S(Nat.max(depth a)(depth b)))<=pair(encode a)(encode b)).
 intro h;destruct(Nat.le_ge_cases(depth a)(depth b))as [ab|ba].
 - rewrite Nat.max_r by exact ab. destruct (Nat.eq_dec(depth b)0)as [z|pos];[rewrite z;change (4<=pair (encode a)(encode b));unfold pair;lia|].
   rewrite Qnext;specialize(ib ltac:(lia));unfold pair;nia.
 - rewrite Nat.max_l by exact ba. destruct (Nat.eq_dec(depth a)0)as [z|pos];[rewrite z;change (4<=pair (encode a)(encode b));unfold pair;lia|].
   rewrite Qnext;specialize(ia ltac:(lia));unfold pair;nia.
Qed.
Lemma paid_depth c h:encode c<=Q h->depth c<=h.
Proof. intro paid;destruct(Nat.le_gt_cases(depth c)h)as [ok|bad];[exact ok|].
 pose proof(lower c ltac:(lia));pose proof(Qstrict _ _ bad);lia. Qed.
Lemma positive_step p:depth(encode_positive(Pos.succ p))<=S(depth(encode_positive p)).
Proof. induction p;cbn [Pos.succ encode_positive depth Nat.max];lia. Qed.
Lemma digit_step i:depth(encode_nat(S i))<=S(depth(encode_nat i)).
Proof. unfold encode_nat;rewrite Nat2N.inj_succ;destruct(N.of_nat i);[change (0<=1);lia|apply positive_step]. Qed.
Definition near {n m}(f:Fin n->Fin m):=forall i,fin_number(f i)=fin_number i \/ fin_number(f i)=S(fin_number i).
Lemma weaken n m (f:Fin n->Fin m):near f->near(weak f).
Proof. intros h i;dependent elimination i as [fzero|fsucc j];[left;reflexivity|].
 specialize(h j);change(S(fin_number(f j))=S(fin_number j) \/ S(fin_number(f j))=S(S(fin_number j)));lia. Qed.
Lemma index_bound n m (f:Fin n->Fin m)(h:near f)i:
 depth(encode_nat(fin_number(f i)))<=S(depth(encode_nat(fin_number i))).
Proof. destruct(h i)as [same|more];[rewrite same;lia|rewrite more;apply digit_step]. Qed.
Lemma term_shift n(t:Term nat n):forall m(f:Fin n->Fin m),near f->term_depth(rename f t)<=S(term_depth t).
Proof. induction t;intros m rho close;unfold term_depth in *;cbn [rename encode_term depth Nat.max];
 repeat match goal with H:forall _ _,near _ -> _ |- _=>first[specialize(H _ (weak rho)(weaken _ _ rho close))|specialize(H _ rho close)]end;
 try pose proof(index_bound _ _ rho close f0);try lia.
 all:match goal with i:Fin _ |- _=>pose proof(index_bound _ _ rho close i);lia end.
Qed.
Lemma step_shift n(p:StepCode n):forall m(rho:Fin n->Fin m),near rho->step_depth(CertificateRenaming.rename_step p rho)<=S(step_depth p).
Proof. induction p;intros m rho close;unfold step_depth in *;cbn [CertificateRenaming.rename_step encode_step depth Nat.max];
 repeat match goal with H:forall _ _,near _ -> _ |- _=>first[specialize(H _ (weak rho)(weaken _ _ rho close))|specialize(H _ rho close)]end;
 repeat match goal with |- context[encode_term(rename ?g ?a)]=>let h:=fresh in
 pose proof(term_shift _ a _ g ltac:(first[exact close|apply weaken,close]))as h;unfold term_depth in h;generalize dependent(depth(encode_term(rename g a)));intros end;lia.
Qed.
Lemma eq_shift n(e:EqualityCode n)(m:nat)(f:Fin n->Fin m)(close:near f):
 eq_depth(CertificateRenaming.rename_equality e f)<=S(eq_depth e).
Proof. induction e;unfold eq_depth in *;cbn [CertificateRenaming.rename_equality encode_equality depth Nat.max];try lia;
 first[apply le_n_S;apply term_shift,close|apply le_n_S;apply step_shift,close]. Qed.
Print Assumptions upper.
Print Assumptions eq_shift.
