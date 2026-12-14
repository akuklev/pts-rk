(** Bridge the literal EA selector and the pass ticket to the standard
    numerical interpretation. These are witness sizes, independently of
    the size of the table which was used to post them. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts CertificateSerialization.
From ManuscriptWeakHead Require Import TaggedSyntax PassMachine CheckedEquations.
From AgreementIntegration Require Import AgreementSelectorEvaluation.
From ManuscriptProjectionCost Require SelectorKey.
From ManuscriptPassCertificateCost Require Composition Hit Double.
From ManuscriptProjectionFeasibility Require Import PhysicalDepth ErasureDepth Projection.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition slots {n} a b (A:expr n)(B:expr(S n)):=let x:=erase A in let y:=abs(erase B) in
 [encode_nat(index a);encode_nat(index b);encode_term(shift x);encode_term(shift y);encode_term x;encode_term y].
Definition register {n} a b (A:expr n)(B:expr(S n)) i:=nth i(slots a b A B)(StructuralCodes.Atom NZero).
Lemma input_depth n a b(A:expr n)(B:expr(S n)) i:
 depth(register a b A B i)<=32*(1+term_depth(full(product a b A B)))+5.
Proof.
 pose proof(ErasureDepth.bounded _ A);pose proof(ErasureDepth.bounded _ B).
 pose proof(ErasureDepth.sh _ (erase A));pose proof(ErasureDepth.sh _ (abs(erase B))).
 pose proof(ErasureDepth.binder _ (erase B)).
 pose proof(ErasureDepth.index0 n a)as oa;pose proof(ErasureDepth.index0 n b)as ob.
 rewrite !ErasureDepth.sort0 in oa,ob.
 unfold register,slots;cbn [full];unfold tags;rewrite ErasureDepth.pi,!ErasureDepth.app0,!ErasureDepth.sort0.
 destruct i as [|[|[|[|[|[|i]]]]]];cbn [nth];unfold term_depth in *;try lia;destruct i;cbn;lia.
Qed.
Lemma shell_value s v h (val:nat->nat):
 (forall i,term_value val(v i)<=Q h)->term_value val(SelectorKey.value s v)<=Q(3+h+2*SelectorKey.charge s).
Proof. intro fits;induction s as [i|i|s ih t it].
 - eapply Nat.le_trans;[apply fits|apply Qmono;cbn;lia].
 - change(term_value val(numeral i)<=Q(3+h+2*i));rewrite numeral_value.
   unfold Q. pose proof(Nat.pow_gt_lin_r 2 (3+h+2*i) ltac:(lia))as inner.
   pose proof(Nat.pow_gt_lin_r 2 (2^(3+h+2*i)) ltac:(lia));lia.
 - cbn [SelectorKey.value SelectorKey.charge];rewrite pair_value.
   set(k:=3+h+2*Nat.max(SelectorKey.charge s)(SelectorKey.charge t)).
   replace (3+h+2*S(Nat.max(SelectorKey.charge s)(SelectorKey.charge t))) with (S(S k))by(unfold k;lia).
   rewrite !Qnext;apply fourth;[unfold k;rewrite <-Nat.add_assoc;apply Qbase|
     eapply Nat.le_trans;[exact ih|apply Qmono;unfold k;lia]|eapply Nat.le_trans;[exact it|apply Qmono;unfold k;lia]].
Qed.
Definition literal_key {n} f a b (A:expr n)(B:expr(S n)):=
 let v i:=literal(register a b A B i) in SelectorKey.key f(v 0)(v 1)(v 2)(v 3)(v 4)(v 5).
Theorem selector_number n f a b (A:expr n)(B:expr(S n)) val:
 term_value val(literal_key f a b A B)<=Q(64*(1+term_depth(full(product a b A B)))+260).
Proof.
 pose(v:=fun i=>literal(register a b A B i));change(term_value val (SelectorKey.key f(v 0)(v 1)(v 2)(v 3)(v 4)(v 5))<=Q(64*(1+term_depth(full(product a b A B)))+260));rewrite <-(SelectorKey.represented f v).
 set(h:=32*(1+term_depth(full(product a b A B)))+5).
 assert(inputs:forall i,term_value val(v i)<=Q(3+2*h)).
 { intro i;unfold v;rewrite literal_value;eapply Nat.le_trans;[apply upper|apply Qmono;unfold h;pose proof(input_depth _ a b A B i);lia]. }
 eapply Nat.le_trans;[exact(shell_value _ v _ val inputs)|apply Qmono].
 assert(SelectorKey.charge(SelectorKey.shape f)<=120)by(destruct f;vm_compute;lia).
 unfold h;lia.
Qed.
Definition literal_joins {n} f a b(A:expr n)(B:expr(S n)) val {x y}(l:@equation n x y):=
 number l=term_value val(literal_key f a b A B).
Corollary endpoint_depth n f a b(A:expr n)(B:expr(S n))val x y (l:@equation n x y)h:
 literal_joins f a b A B val l->term_depth(full(product a b A B))<=h->height l<=64*(1+h)+260.
Proof. intros key price;apply paid_depth;change(number l<=Q(64*(1+h)+260));rewrite key.
 eapply Nat.le_trans;[apply selector_number|apply Qmono;lia]. Qed.
Lemma fields_value val xs:term_value val(codes xs)=fold_right pair(tag_number GEmpty)(map(term_value val)xs).
Proof. induction xs;[reflexivity|cbn [codes map fold_right];rewrite pair_value,IHxs;reflexivity]. Qed.
Theorem ticket_exact val B a g A T f u p q t:
 holds val(Composition.ticket B(Hit.whole a g A T f u p q)t) <->
 term_value val t<=Q(weight(term_value val B)(app_key(map(term_value val)[a;g;A;T;f;u])(term_value val p)(term_value val q))).
Proof.
 unfold Composition.ticket,Composition.weight,Composition.factor,Double.ceiling,Hit.whole,TypingProgram.node,unary;
 cbn [holds term_value];rewrite pair_value,fields_value;unfold app_key,weight,Q;cbn [map List.app fold_right];
 replace(term_value val(numeral 8))with 8 by reflexivity;replace(term_value val(atom CApplication))with(tag_number CApplication) by reflexivity;
 replace(8+S(term_value val B))with(term_value val B+9)by lia;replace(S(term_value val p))with(term_value val p+1)by lia;
 rewrite ?Nat.add_1_r;reflexivity. Qed.
Print Assumptions selector_number.
Print Assumptions ticket_exact.
