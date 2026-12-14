(** Native counterpart of the literal transitivity/selector graft in
    Prices.chain.  Every stage constructs a checked equation at its endpoints. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes CertificateSerialization CertificateEqualityOperations CertificateRenaming.
From ManuscriptWeakHead Require Import TaggedSyntax CheckedEquations.
From ManuscriptProjectionFeasibility Require Import PhysicalDepth.
Import ListNotations StructuralCodes NativeProofCodes.NativeProofCodes ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition height {n s t}(e:@equation n s t):=eq_depth(proj1_sig e).
Definition number {n s t}(e:@equation n s t):=encode(encode_equality(proj1_sig e)).
Definition field {n s t x y} (side:Term nat n)(old:equation s t)
 (left:equation(app s side)x)(right:equation(app t side)y):equation x y:=
 compose(compose(reverse left)(operator side old))right.
Definition graft {n}(u:Term nat n)(e:EqualityCode n):=
 CertificateEqualityOperations.lift_equality(fun f=>app f u)(fun p=>AppLeft p u)e.
Lemma graft_depth n(u:Term nat n)(e:EqualityCode n):
 eq_depth(graft u e)<=eq_depth e+term_depth u+2.
Proof. unfold graft,eq_depth,term_depth;induction e;
 cbn [CertificateEqualityOperations.lift_equality encode_equality encode_step encode_term depth Nat.max] in *;lia. Qed.
Lemma graft_keeps n(u:Term nat n)(e:EqualityCode n):eq_depth e<=eq_depth(graft u e).
Proof. unfold graft,eq_depth;induction e;
 cbn [CertificateEqualityOperations.lift_equality encode_equality encode_step encode_term depth Nat.max] in *;lia. Qed.
Lemma field_shape n s t x y (side:Term nat n)(e:equation s t)(l:equation(app s side)x)(r:equation(app t side)y):
 proj1_sig(field side e l r)=Transitivity(Transitivity(Symmetry(proj1_sig l))(graft side(proj1_sig e)))(proj1_sig r).
Proof. reflexivity. Qed.
Lemma field_depth n s t x y (side:Term nat n)(e:equation s t)(l:equation(app s side)x)(r:equation(app t side)y):
 height(field side e l r)<=Nat.max(height e)(Nat.max(height l)(height r))+term_depth side+7.
Proof. unfold height;rewrite field_shape;pose proof(graft_depth _ side (proj1_sig e))as h;
 change(2+Nat.max(2+Nat.max(S(eq_depth(proj1_sig l)))(eq_depth(graft side(proj1_sig e))))(eq_depth(proj1_sig r)) <= Nat.max(eq_depth(proj1_sig e))(Nat.max(eq_depth(proj1_sig l))(eq_depth(proj1_sig r)))+term_depth side+7);lia. Qed.
Lemma moved n s t (e:@equation n s t):
 height(renamed fsucc e)<=S(height e).
Proof. destruct e as [p [yes [<- <-]]];change(eq_depth(CertificateRenaming.rename_equality p fsucc)<=S(eq_depth p)).
 apply eq_shift;intro i;right;reflexivity. Qed.
Lemma selector_depth n(i:TaggedSyntax.select_type n)
 (choice:i=field1 n \/ i=field2 n \/ i=field3 n \/ i=field4 n):
 term_depth(selector i)<=12.
Proof. destruct choice as [a|[a|[a|a]]];subst i;vm_compute;lia. Qed.
Lemma fresh_depth n:term_depth(@var nat (S n) fzero)<=12.
Proof. change(1<=12);lia. Qed.

(** A field step supplies the two local endpoint reductions. Opening a
    codomain uses a move under a binder followed by a field step with the
    fresh variable. The input equality itself can be arbitrarily deep. *)
Inductive chain(base:nat):forall n(s t:Term nat n),equation s t->nat->Prop:=
| start n s t(e:@equation n s t):height e<=base->chain base n s t e 0
| project n s t x y(side:Term nat n)e l r count:
 chain base n s t e count->term_depth side<=12->
 height l<=base->height r<=base->
 chain base n x y (@field n s t x y side e l r)(S count)
| under n s t(e:@equation n s t) count:
 chain base n s t e count->chain base (S n)(shift s)(shift t)(renamed fsucc e)(S count).
Theorem depth_after base n s t(e:@equation n s t)k:
 chain base n s t e k->height e<=base+19*k.
Proof. induction 1;[lia|pose proof(field_depth _ _ _ _ _ side e l r);lia|eapply Nat.le_trans;[apply moved|lia]]. Qed.
Definition weight B key:=(B+9)*(key+1).
Definition app_key (prefix:list nat)p q:=pair(tag_number CApplication)
 (fold_right pair (tag_number GEmpty)(prefix++[p;q])).
Lemma suffix prefix x:x<=fold_right pair x prefix.
Proof. induction prefix as [|a rest ih];[reflexivity|cbn [fold_right];pose proof(pair_bounds a (fold_right pair x rest));lia]. Qed.
Lemma surplus prefix p q:1024*(p+1)<=app_key prefix p q+1.
Proof. unfold app_key;rewrite fold_right_app.
 set(a:=pair q(tag_number GEmpty)).
 assert(big:1024*(p+1)<=pair p a).
 {
   assert(large:708<=a)by(unfold a,pair;change(tag_number GEmpty)with 26;nia).
   unfold pair;nia. }
 pose proof(suffix prefix(pair p a)).
 pose proof(pair_bounds (tag_number CApplication)(fold_right pair(pair p a)prefix));change(1024*(p+1)<=pair(tag_number CApplication)(fold_right pair(pair p a)prefix)+1);lia. Qed.
(** Physical accounting allows three projection operations per old-key
    unit. The 260 extra levels also cover the literal selector endpoints. *)
Theorem application_ticket B p q prefix n s t(e:@equation n s t) k:
 chain (64*(weight B p+1)+260) n s t e k->k<=3*(p+1)->
 number e<=Q(weight B(app_key prefix p q)).
Proof. intros path count;pose proof(depth_after _ _ _ _ _ _ path)as d.
 eapply Nat.le_trans;[apply upper|apply Qmono].
 change(3+2*height e<=weight B(app_key prefix p q)).
 pose proof(surplus prefix p q)as mass.
 pose proof(Nat.mul_le_mono_l _ _ (B+9) mass)as credit.
 unfold weight in *;nia. Qed.

Fixpoint pad {n s t}(k:nat)(e:@equation n s t):equation s t:=
 match k with 0=>e|S i=>reverse(reverse(pad i e))end.
Lemma padded n s t(e:@equation n s t)k:2*k<=height(pad k e).
Proof. induction k;[lia|change(2*S k<=S(S(height(pad k e))));lia]. Qed.
Theorem operand_only_fails n s t x y (side:Term nat n)(e:equation s t)
 (l:equation(app s side)x)(r:equation(app t side)y) B q:
 exists k, Q(weight B q)<number(field side(pad k e)l r).
Proof. exists(S(weight B q));apply Nat.nle_gt;intro cash.
 pose proof(paid_depth _ _ cash)as bound;change(height(field side(pad (S(weight B q)) e)l r)<=weight B q)in bound.
 pose proof(padded _ _ _ e (S(weight B q)))as d.
 pose proof(graft_keeps _ side (proj1_sig(pad (S(weight B q)) e)))as g.
 unfold height in bound;rewrite field_shape in bound.
 change(2+Nat.max(2+Nat.max(S(height l))(eq_depth(graft side(proj1_sig(pad (S(weight B q)) e)))))(height r)<=weight B q)in bound. unfold height in d;lia.
Qed.
Print Assumptions application_ticket.
Print Assumptions operand_only_fails.
