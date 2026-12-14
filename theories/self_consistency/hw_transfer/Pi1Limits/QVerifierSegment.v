(** Actual substructure on an external initial semiring cut. Exponent has
    its restricted graph; totality of exponent on the subtype is unused. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
 EANativeOrder EAPredicateCut HSetSemantics.
Unset Implicit Arguments.

Record semiring (M:ea_rel_structure) (D:er_carrier M->Prop) : Prop := {
 initial:epn_initial_segment M D;
 zeros:forall z,er_zero M z -> D z;
 successors:forall x y,D x -> er_successor M x y -> D y;
 sums:forall x y v,D x -> D y -> er_addition M x y v -> D v;
 products:forall x y v,D x -> D y -> er_multiplication M x y v -> D v
}.
Definition segment M D (base:{x:er_carrier M | D x}) : ea_rel_structure :=
 let v:=@proj1_sig _ D in
 {|er_carrier:={x | D x};er_default:=base;
   er_equality:=fun x y=>er_equality M (v x) (v y);er_zero:=fun x=>er_zero M(v x);
   er_successor:=fun x y=>er_successor M(v x)(v y);
   er_addition:=fun x y z=>er_addition M(v x)(v y)(v z);
   er_multiplication:=fun x y z=>er_multiplication M(v x)(v y)(v z);
   er_exponent:=fun x y=>er_exponent M(v x)(v y);er_order:=fun x y=>er_order M(v x)(v y)|}.
Fixpoint polynomial t := match t with Var _|Fn0 _=>true
 |Fn1 f a=>(f=?0)&&polynomial a |Fn2 _ a b=>polynomial a && polynomial b end.
Fixpoint pure f := match f with Eq a b|Rel2 _ a b=>polynomial a && polynomial b
 |Rel1 _ a=>polynomial a |Rel3 _ a b c=>polynomial a && polynomial b && polynomial c
 |Imp a b=>pure a && pure b |Not a|All a=>pure a end.

Section Absolute.
Context (M:ea_rel_structure) (classic:h_classical) (hm:er_model M)
 (D:er_carrier M->Prop) (cut:semiring M D) (base:{x | D x}).
Let J:=segment M D base.
Let A:=er_model_algebra M hm.
Definition match_env (sigma:er_valuation J) (rho:er_valuation M) :=
 forall i,rho i=proj1_sig(sigma i).
Lemma match_next sigma rho (fit:match_env sigma rho) (x:er_carrier J):
 match_env (er_extend J x sigma) (er_extend M (proj1_sig x) rho).
Proof. intros [|i];[reflexivity|apply fit]. Qed.

Lemma inside t (hp:polynomial t=true) rho
 (vars:forall i,occurs_term i t=true -> D(rho i)) v :
 er_term_denote M rho t v -> D v.
Proof.
 revert rho vars v;induction t;intros rho vars v val.
 - apply(initial M D cut v (rho n));[|apply vars,Nat.eqb_refl].
   exact(proj1(er_order_proper M A (rho n) v (rho n) (rho n) val (er_eq_refl M A _))
     (ean_order_reflexive M classic hm (rho n))).
 - exact(zeros M D cut v val).
 - destruct n;[|discriminate]. destruct val as [a [source edge]].
   apply(successors M D cut a v);[eapply IHt;eauto|exact edge].
 - apply andb_true_iff in hp as [ha hb]. destruct val as (a & b & pa & pb & edge).
   assert(da:D a) by (apply(IHt1 ha rho);[intros i hi;apply vars,orb_true_iff;auto|exact pa]).
   assert(db:D b) by (apply(IHt2 hb rho);[intros i hi;apply vars,orb_true_iff;auto|exact pb]).
   destruct n;[exact(sums M D cut a b v da db edge)|exact(products M D cut a b v da db edge)].
Qed.

Lemma term_agreement t (hp:polynomial t=true) sigma rho (fit:match_env sigma rho) v :
 er_term_denote J sigma t v <-> er_term_denote M rho t (proj1_sig v).
Proof.
 revert v;induction t;intro v.
 - cbn;now rewrite fit.
 - reflexivity.
 - destruct n;[|discriminate]. cbn in hp.
   split.
   + intros [x [xt xy]];exists(proj1_sig x);split;[apply(proj1(IHt hp x)),xt|exact xy].
   + intros [x [xt xy]].
     assert(dx:D x) by (apply(inside t hp rho);[intros i _;rewrite fit;apply proj2_sig|exact xt]).
     exists(exist D x dx);split;[apply(proj2(IHt hp _)),xt|exact xy].
 - apply andb_true_iff in hp as [ha hb]. split.
   + intros (x & y & px & py & edge);exists(proj1_sig x),(proj1_sig y).
     split;[apply(proj1(IHt1 ha x)),px|]. split;[apply(proj1(IHt2 hb y)),py|].
     destruct n;exact edge.
   + intros (x & y & px & py & edge).
     assert(dx:D x) by (apply(inside t1 ha rho);[intros i _;rewrite fit;apply proj2_sig|exact px]).
     assert(dy:D y) by (apply(inside t2 hb rho);[intros i _;rewrite fit;apply proj2_sig|exact py]).
     exists(exist D x dx),(exist D y dy);split;[apply(proj2(IHt1 ha _)),px|].
     split;[apply(proj2(IHt2 hb _)),py|destruct n;exact edge].
Qed.

Lemma atomic R (a b:term) sigma rho (fit:match_env sigma rho)
 (ha:polynomial a=true)(hb:polynomial b=true):
 (exists x y,er_term_denote J sigma a x /\ er_term_denote J sigma b y /\ R(proj1_sig x)(proj1_sig y)) <->
 (exists x y,er_term_denote M rho a x /\ er_term_denote M rho b y /\ R x y).
Proof.
 split.
 - intros (x & y & px & py & edge);exists(proj1_sig x),(proj1_sig y).
   split;[apply(proj1(term_agreement a ha sigma rho fit x)),px|].
   split;[apply(proj1(term_agreement b hb sigma rho fit y)),py|exact edge].
 - intros (x & y & px & py & edge).
   assert(dx:D x) by (apply(inside a ha rho);[intros i _;rewrite fit;apply proj2_sig|exact px]).
   assert(dy:D y) by (apply(inside b hb rho);[intros i _;rewrite fit;apply proj2_sig|exact py]).
   exists(exist D x dx),(exist D y dy);split;[apply(proj2(term_agreement a ha sigma rho fit _)),px|].
   split;[apply(proj2(term_agreement b hb sigma rho fit _)),py|exact edge].
Qed.

Theorem agreement f (bd:bounded f) (pf:pure f=true) sigma rho (fit:match_env sigma rho) :
 er_formula_denote J sigma f <-> er_formula_denote M rho f.
Proof.
 revert sigma rho fit;induction bd;intros sigma rho fit;cbn [pure] in pf.
 - apply andb_true_iff in pf as [ha hb];apply(atomic (er_equality M));assumption.
 - reflexivity.
 - destruct r;[|reflexivity]. apply andb_true_iff in pf as [ha hb];apply(atomic (er_order M));assumption.
 - reflexivity.
 - cbn [er_formula_denote];now rewrite (IHbd pf sigma rho fit).
 - apply andb_true_iff in pf as [ha hb]. cbn [er_formula_denote];now rewrite (IHbd1 ha sigma rho fit),(IHbd2 hb sigma rho fit).
 - apply andb_true_iff in pf as [guard body];cbn in guard.
   split.
   + intros all x leq. destruct leq as (v & b & xv & bound & vb).
     assert(db:D b).
     { apply(inside t guard (er_extend M x rho));[|exact bound].
       intros [|i] hi;[congruence|cbn;rewrite fit;apply proj2_sig]. }
     assert(xb:er_order M x b) by
       (apply(proj2(er_order_proper M A x v b b xv (er_eq_refl M A b))),vb).
     pose(dx:=initial M D cut x b xb db). pose(xx:=exist D x dx).
     pose(ext:=match_next sigma rho fit xx).
     apply(proj1(IHbd body _ _ ext)),(all xx).
     apply(proj2(atomic (er_order M) (Var 0) t _ _ ext eq_refl guard)).
     exists v,b;auto.
   + intros all x leq. pose(ext:=match_next sigma rho fit x).
     apply(proj2(IHbd body _ _ ext)),(all (proj1_sig x)).
     exact(proj1(atomic (er_order M) (Var 0) t _ _ ext eq_refl guard) leq).
Qed.
End Absolute.
Print Assumptions agreement.
