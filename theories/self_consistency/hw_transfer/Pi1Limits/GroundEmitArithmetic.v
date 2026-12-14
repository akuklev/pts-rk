(** Numeral deductions for bounded first-order tests in functional R. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From Pi1Limits Require GroundEmitFold GroundEmitRules.
Import ListNotations FirstOrder FunctionalSyntax GroundEmitRules GroundEmitFold.

Lemma replace_name {n} G (e:nat->term n) i A x y:
 derives G(equal x y)->derives G(fm(set e i x)A)->derives G(fm(set e i y)A).
Proof. intros E D;rewrite <-instance in D|-*;eapply equality_replace;eauto. Defined.
Definition two {n} (x y:term n) := set(set (@empty n) 0 x) 1 y.
Lemma two_names {n} G A (x y x' y':term n):
 derives G(equal x x')->derives G(equal y y')->derives G(fm(two x y)A)->derives G(fm(two x' y')A).
Proof. intros X Y P. eapply(replace_name G _ 1 A _ _ Y).
 eapply eq_rect_r with (x:=fm(set(set empty 1 y)0 x')A).
 - eapply(replace_name G _ 0 A _ _ X).
   eapply eq_rect_r;[exact P|apply fm_ext;intros [|[|i]];reflexivity].
 - apply fm_ext;intros [|[|i]];reflexivity.
Defined.
Fixpoint value v t:=match t with V i=>v i|N j=>j|Next t=>S(value v t)
 |Plus t u=>value v t+value v u|Times t u=>value v t*value v u end.
Lemma args {n} G (x y a b z:term n) op (F:expr->expr->expr) (op_ok:forall (e:nat->term n),
 tm e(F(V 0)(V 1))=op(e 0)(e 1)):
 derives G(equal x a)->derives G(equal y b)->derives G(equal(op a b)z)->derives G(equal(op x y)z).
Proof.
 intros X Y E. pose(A:=Eq(F(V 0)(V 1))(V 2)).
 assert(H:derives G(fm(set(set(set empty 2 z)1 b)0 a)A)) by(unfold A;cbn [fm tm];rewrite op_ok;exact E).
 pose(J:=replace_name G _ 0 A _ _ (eq_sym_rule _ _ _ X) H).
 assert(K:derives G(fm(set(set(set empty 2 z)0 x)1 b)A)).
 { eapply eq_rect_r;[exact J|apply fm_ext;intros [|[|i]];reflexivity]. }
 pose(O:=replace_name G _ 1 A _ _ (eq_sym_rule _ _ _ Y) K).
 unfold A in O;cbn [fm tm]in O;rewrite op_ok in O;exact O.
Defined.
Lemma ground_term {n} G v t: @derives n G(equal(tm(names v)t)(numeral(value v t))).
Proof.
 induction t;cbn [tm value];try apply equality_refl.
 - exact(args G _ (@zero n) _ zero _ (fun x _=>successor x)(fun x _=>Next x)
   (fun _=>eq_refl) IHt (equality_refl _ _ _) (equality_refl _ _ _)).
 - exact(args G _ _ _ _ _ addition Plus (fun _=>eq_refl) IHt1 IHt2 (theory _ _ _ (ax_add _ _))).
 - exact(args G _ _ _ _ _ multiplication Times (fun _=>eq_refl) IHt1 IHt2 (theory _ _ _ (ax_mul _ _))).
Defined.

Definition proves v A := forall n G,@derives n G(fm(names v)A).
Definition rejects v A := forall n G,@derives n G(neg(fm(names v)A)).
Lemma bounded_excludes v i k A (apart:i<>k)(all:forall j,j<=v k->rejects(set v i j)A):
 rejects v(witness i(V k)A).
Proof.
 intros n G;apply implication_intro.
 eapply existential_elim;[apply here_rule|].
 set(env:=@names (S n) v).
 cbn [frename].
 match goal with |-derives (?T::?Ctx) _=>pose(P:=here_rule Ctx T)end.
 pose(B:=conjunction_left _ _ _ _ P);pose(H:=conjunction_right _ _ _ _ P).
 assert(K:(k=?i)=false)by(apply Nat.eqb_neq;lia).
 assert(B0:less_equal (up (@names n v)i i)(up (@names n v)i k)=less_equal(variable fzero)(numeral(v k))).
 { unfold up,set,names;rewrite K,Nat.eqb_refl,rename_numeral;reflexivity. }
 match type of B with derives ?Ctx _ => pose(bound:=eq_rect _ (fun F=>derives Ctx F) B _ B0)end.
 eapply implication_elim;[|exact H].
 match goal with |-derives ?C _ =>change(derives C (neg(fm(up (@names n v)i)A))) end.
 assert(E:fm(up (@names n v)i)A=fm(set env i(variable fzero))A).
 { apply fm_ext;intro j;unfold up,set,env,names;destruct(j=?i);auto using rename_numeral. }
 rewrite E;match goal with |-derives ?C _=>change(derives C (fm(set env i(variable fzero))(Not A))) end.
 rewrite <-(instance env i (Not A) (variable fzero)).
 apply(bound_instance _ (v k));[exact bound|].
 intros j Hj;rewrite instance;unfold env;rewrite at_name;apply all,Hj.
Defined.
Lemma by_atom {n} G (x y:term n) a b A :
 derives G(equal x(numeral a))->derives G(equal y(numeral b))->
 derives G(fm(two(numeral a)(numeral b))A)->derives G(fm(two x y)A).
Proof. intros X Y;apply two_names;now apply eq_sym_rule. Defined.
Lemma eq_yes v t u : value v t=value v u->proves v(Eq t u).
Proof. intros H n G;eapply (by_atom _ _ _ _ _ (Eq(V 0)(V 1)) (ground_term G v t)(ground_term G v u));cbn [fm tm];unfold two,set;cbn;rewrite H;apply equality_refl. Defined.
Lemma eq_no v t u : value v t<>value v u->rejects v(Eq t u).
Proof. intros H n G;eapply (by_atom _ _ _ _ _ (Not(Eq(V 0)(V 1))) (ground_term G v t)(ground_term G v u));apply theory,ax_neq,H. Defined.
Lemma le_yes v t u : value v t<=value v u->proves v(Le t u).
Proof. intros H n G;eapply (by_atom _ _ _ _ _ (Le(V 0)(V 1)) (ground_term G v t)(ground_term G v u));apply numeral_order,H. Defined.
Lemma both v A B:proves v A->proves v B->proves v(Both A B).
Proof. intros P Q n G;apply conjunction_intro;auto. Defined.
Lemma put v i A j : proves(set v i j)A -> proves v(Ex i A).
Proof. intros P n G;apply(existential_intro _ _ _ (numeral j));rewrite instance, at_name;apply P. Defined.

Print Assumptions ground_term.
Print Assumptions bounded_excludes.
