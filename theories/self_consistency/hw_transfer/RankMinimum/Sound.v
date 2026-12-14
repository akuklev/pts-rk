(** Classical R deductions are valid after restricting to the initial segment.
    Keep the metatheoretic double-negation elimination explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From GenRule Require Rule.
From RankMinimum Require Import Segments Semantics.
Import FirstOrder FunctionalSyntax ListNotations.
Definition dne:=forall P:Prop,~~P->P.
Lemma num_nat {n}(r:Fin n->nat) k:@eval naturals n r(FunctionalSyntax.numeral k)=k.
Proof. rewrite num. induction k;cbn;congruence. Qed.
Lemma flat_intro {M n} D (r:Fin n->carrier M) xs A:
 In A xs->sat D r A->sat D r(flat_disjunction xs).
Proof. induction xs as[|B xs ih];cbn [In flat_disjunction fold_right neg sat];[contradiction|].
 intros [<-|h] ok no;[contradiction|exact(ih h ok)]. Qed.
Lemma flats {M n} D (r:Fin n->carrier M) xs (abs:forall B,In B xs->(sat full r B<->sat D r B)):
 sat full r(flat_disjunction xs)<->sat D r(flat_disjunction xs).
Proof. induction xs as[|b xs ih];cbn [flat_disjunction fold_right sat neg];[reflexivity|].
 rewrite(abs b (or_introl eq_refl)),ih;[reflexivity|intros B h;apply abs;now right]. Qed.
Lemma axioms {M n}(arith:ambient M) (D:carrier M->Prop) (p:formula n)(ax:axiom p)r:sat D r p.
Proof.
 destruct ax.
 - refine(arith _ _ _ r : sat full r (equal (FirstOrder.addition (FunctionalSyntax.numeral m)(FunctionalSyntax.numeral k))(FunctionalSyntax.numeral(m+k)))).
   intro v;cbn [sat eval];now rewrite !num_nat.
 - refine(arith _ _ _ r : sat full r (equal (FirstOrder.multiplication (FunctionalSyntax.numeral m)(FunctionalSyntax.numeral k))(FunctionalSyntax.numeral(m*k)))).
   intro v;cbn [sat eval];now rewrite !num_nat.
 - refine(arith _ _ _ r : sat full r (neg(equal (FunctionalSyntax.numeral m)(FunctionalSyntax.numeral k)))).
   intro v;cbn [neg sat];rewrite !num_nat;assumption.
 - set(F:=universal(implication(less_equal(variable fzero)(@FunctionalSyntax.numeral(S n)k))
    (flat_disjunction(map(fun i=>equal(variable fzero)(FunctionalSyntax.numeral i))(seq 0(S k)))))).
   assert(H:forall v,@sat naturals n full v F).
   { intros v x _ fit;cbn [eval sat fin_match]in fit;rewrite num_nat in fit.
     apply(flat_intro _ _ _ (equal(variable fzero)(FunctionalSyntax.numeral x))).
     - apply in_map_iff;exists x;split;[reflexivity|apply in_seq;change(x<=k)in fit;lia].
     - cbn [sat eval fin_match];rewrite num_nat;reflexivity. }
   intros x dx fit;apply flats;[|exact(arith n F H r x I fit)].
   intros B inc;apply in_map_iff in inc as [i [<- _]];reflexivity.
 - set(F:=universal(flat_disjunction[less_equal(variable fzero)(@FunctionalSyntax.numeral(S n)k);
      less_equal(FunctionalSyntax.numeral k)(variable fzero)])).
   assert(H:forall v,@sat naturals n full v F).
   { intros v x _;destruct(Nat.le_ge_cases x k).
     - apply(flat_intro _ _ _ (less_equal(variable fzero)(FunctionalSyntax.numeral k)));[now left|cbn [sat eval fin_match];now rewrite num_nat].
     - apply(flat_intro _ _ _ (less_equal(FunctionalSyntax.numeral k)(variable fzero)));[now right;left|cbn [sat eval fin_match];now rewrite num_nat]. }
   intros x dx;exact(arith n F H r x I).
Qed.

Lemma sub_terms {M m n} (f:Fin m->term n) (r:Fin n->carrier M) z (eq:forall j,eval r(f j)=z j)t:
 eval r(tsubst f t)=eval z t.
Proof. induction t;cbn;congruence. Qed.
Lemma substitution {M m} D (p:formula m):forall n (f:Fin m->term n) (r:Fin n->carrier M) z,
 (forall j,eval r(f j)=z j)->(sat D r(fsubst f p)<->sat D z p).
Proof.
 induction p;intros n' f r z eq;cbn [fsubst sat].
 - now rewrite !(sub_terms f r z eq).
 - now rewrite !(sub_terms f r z eq).
 - reflexivity.
 - now rewrite (IHp1 _ f r z eq),(IHp2 _ f r z eq).
 - now rewrite (IHp1 _ f r z eq),(IHp2 _ f r z eq).
 - now rewrite (IHp1 _ f r z eq),(IHp2 _ f r z eq).
 - assert(E:forall x j,eval(fin_match x r)(lift_sub f j)=fin_match x z j).
   { intros;dependent elimination j;[reflexivity|cbn [lift_sub fin_match];now rewrite lift]. }
   split;intros h x dx;apply(IHp _ _ _ _ (E x)),h,dx.
 - assert(E:forall x j,eval(fin_match x r)(lift_sub f j)=fin_match x z j).
   { intros;dependent elimination j;[reflexivity|cbn [lift_sub fin_match];now rewrite lift]. }
   split;intros [x [dx body]];exists x;split;[exact dx|apply(IHp _ _ _ _ (E x)),body|exact dx|apply(IHp _ _ _ _ (E x)),body].
Qed.
Lemma inst {M n} D (r:Fin n->carrier M) p t:
 sat D r(instantiate p t)<->sat D(fin_match(eval r t)r)p.
Proof. apply substitution;intro j;dependent elimination j;reflexivity. Qed.
Lemma fresh {M n} D (r:Fin n->carrier M)x p:
 sat D(fin_match x r)(frename fsucc p)<->sat D r p.
Proof. rewrite <-(GenRule.Rule.variable_formulas _ _ fsucc _ (fun j=>@eq_refl _ (variable(fsucc j)))).
 apply substitution;intro j;reflexivity. Qed.
Definition live {M n} D (r:Fin n->carrier M):=forall i,D(r i).
Lemma enter {M n} D (r:Fin n->carrier M)x:live D r->D x->live D(fin_match x r).
Proof. intros h a j;dependent elimination j;[exact a|apply h]. Qed.
Lemma term_in {M n} D (cut:@initial M D)(r:Fin n->carrier M)(live:live D r)t:D(eval r t).
Proof. induction t;cbn;auto using (standard D cut 0),(Segments.successor D cut),(Segments.addition D cut),(Segments.multiplication D cut). Qed.
Definition context {M n} D (r:Fin n->carrier M) G:=forall p,In p G->sat D r p.
Lemma extend {M n} D(r:Fin n->carrier M)G p:context D r G->sat D r p->context D r(p::G).
Proof. intros H h q [<-|inG];auto. Qed.
Lemma raised {M n} D(r:Fin n->carrier M) G x:context D r G->context D(fin_match x r)(map(frename fsucc)G).
Proof. intros h q inc;apply in_map_iff in inc as [B [<- inc]];apply fresh,h,inc. Qed.
Theorem sound {M}(arith:ambient M) D (cut:@initial M D)(classical:dne){n} G (p:formula n)(d:derives G p):
 forall r,live D r->context D r G->sat D r p.
Proof.
 induction d;intros r dom hy.
 - apply hy,H.
 - exact(axioms arith D _ H r).
 - intros a;apply IHd;auto using extend.
 - exact(IHd1 _ dom hy (IHd2 _ dom hy)).
 - split;auto.
 - exact(proj1(IHd _ dom hy)).
 - exact(proj2(IHd _ dom hy)).
 - left;auto.
 - right;auto.
 - destruct(IHd1 _ dom hy);[apply IHd2|apply IHd3];auto using extend.
 - intros x dx;apply IHd;auto using enter,raised.
 - apply inst;exact(IHd _ dom hy _ (term_in D cut r dom t)).
 - exists(eval r t);split;[apply term_in;assumption|apply inst,IHd;assumption].
 - destruct(IHd1 _ dom hy)as [x [dx ok]];apply(proj1(fresh D r x B)),IHd2;
   auto using enter,raised,extend.
 - apply classical;exact(IHd _ dom hy).
 - reflexivity.
 - apply inst;pose proof(IHd1 _ dom hy)as same;change(eval r t=eval r u)in same;rewrite <-same;apply inst,IHd2;assumption.
Qed.
Print Assumptions axioms.
Print Assumptions sound.
