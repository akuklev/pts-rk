From Stdlib Require Import Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
From HierarchyTest Require Graphs Arithmetic.
From RankMinimum Require Import Segments.
Import FirstOrder FunctionalSyntax.

Fixpoint eval {M n} (rho:Fin n->carrier M)(t:term n):carrier M:=match t with
| variable i=>rho i | zero=>origin | FirstOrder.successor u=>succ(eval rho u)
| FirstOrder.addition u v=>plus(eval rho u)(eval rho v)
| FirstOrder.multiplication u v=>times(eval rho u)(eval rho v) end.
Fixpoint sat {M n}(D:carrier M->Prop)(rho:Fin n->carrier M)(A:formula n):Prop:=match A with
| equal t u=>eval rho t=eval rho u | less_equal t u=>below(eval rho t)(eval rho u)
| falsity=>False | implication p q=>sat D rho p->sat D rho q | conjunction p q=>sat D rho p /\ sat D rho q
| disjunction p q=>sat D rho p \/ sat D rho q
| universal p=>forall x,D x->sat D(fin_match x rho)p
| existential p=>exists x,D x /\ sat D(fin_match x rho)p end.
Lemma ren {M n m}(f:Fin n->Fin m)(u:Fin m->carrier M)v t (ok:forall j,u(f j)=v j):
 eval u(trename f t)=eval v t.
Proof. induction t;cbn;congruence. Qed.
Lemma lift {M n}(rho:Fin n->carrier M)t x:eval(fin_match x rho)(trename fsucc t)=eval rho t.
Proof. apply ren;reflexivity. Qed.
Lemma num {M n}(rho:Fin n->carrier M)k:eval rho(FunctionalSyntax.numeral k)=Segments.numeral k.
Proof. induction k;cbn;congruence. Qed.
Lemma tmpl {M n}(rho:Fin n->carrier M)(env:nat->term n)v t (eq:forall i,eval rho(env i)=v i):
 eval rho(tm env t)=val v t.
Proof. induction t;cbn;try apply num;congruence. Qed.
Lemma expand {M} D s {n}(rho:Fin n->carrier M)(env:nat->term n)v (eq:forall i,eval rho(env i)=v i):
 sat D rho(fm env s)<->holds D v s.
Proof.
 revert n rho env v eq;induction s;intros;cbn [fm sat holds].
 - now rewrite !(tmpl rho env v _ eq).
 - now rewrite !(tmpl rho env v _ eq).
 - reflexivity.
 - now rewrite (IHs1 _ rho env v eq),(IHs2 _ rho env v eq).
 - now rewrite (IHs1 _ rho env v eq),(IHs2 _ rho env v eq).
 - now rewrite (IHs1 _ rho env v eq),(IHs2 _ rho env v eq).
 - assert(E:forall x j,eval(fin_match x rho)(up env i j)=set v i x j).
   { intros;unfold up,set;destruct(j=?i);cbn;auto;now rewrite lift. }
   split;intros h x dx;apply(IHs _ _ _ _ (E x)),h,dx.
 - assert(E:forall x j,eval(fin_match x rho)(up env i j)=set v i x j).
   { intros;unfold up,set;destruct(j=?i);cbn;auto;now rewrite lift. }
   split;intros [x [dx h]];exists x;split;[exact dx|apply(IHs _ _ _ _ (E x)),h|exact dx|apply(IHs _ _ _ _ (E x)),h].
Qed.
Definition ambient M:=forall n (p:formula n),(forall v,@sat naturals n full v p)->forall v,@sat M n full v p.
Definition bit {M} D (i t:carrier M):=holds D (fun j=>if j=?16 then t else i) HierarchyTest.Graphs.bit_template.
Lemma bit_read {M n} D (rho:Fin n->carrier M)(i t:term n):
 sat D rho(HierarchyTest.Graphs.bit i t)<->bit D(eval rho i)(eval rho t).
Proof. apply expand;intro j;destruct(j=?16);reflexivity. Qed.
Lemma standard_bit i t: @bit naturals full i t <-> AppendixA.FiniteCodes.member i t.
Proof. unfold bit;rewrite std_truth;apply HierarchyTest.Arithmetic.bit_exact. Qed.
Print Assumptions expand.
