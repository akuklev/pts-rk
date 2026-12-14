(** A relational presentation of strip with one simultaneous descent of
    its two right spines. Every rule specifies syntax, even on nonnumerals. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Retained.
From DirectAlgebra Require Import Algebra.
From DirectSymbolic Require Import Demand.
Import Core CommonCodes Structural ListNotations.
Fixpoint drop f e := match f with tip=>e|Machine.fork _ rest=>drop rest (Machine.right e) end.
Lemma right_drop f e : Machine.right(drop f e)=drop f(Machine.right e).
Proof. revert e;induction f;cbn;auto. Qed.
Theorem original f e : drop f e=run strip(Machine.fork f e).
Proof. change(drop f e=iterate e(fun _ a=>Machine.right a)f). revert e;induction f;intro e;cbn;auto.
 rewrite <-IHf2;apply eq_sym,right_drop. Qed.
Lemma empty_right f : drop f tip=tip. Proof. induction f;cbn;auto. Qed.
Local Abbreviation v := NVar.
Definition zero := NClosed Algebra.empty.
Definition node l r := napps(NClosed Algebra.fork_term)[l;r].
Definition data (is:list nat) := map(fun i=>(i,Algebra.C))is.
Definition fields := data [70;71;72].
Definition pred_type := nArrow Algebra.C(nArrow Algebra.C(nArrow Algebra.C(NSort 5))).
Definition atP f e y := napps(v 40)[f;e;y].
Inductive clause := both_empty | fresh | exhausted | descend.
Definition clauses := [both_empty;fresh;exhausted;descend].
Definition arguments c := match c with both_empty=>[]|fresh=>[0;1]|exhausted=>[2;3]|descend=>[2;3;0;1;4] end.
Definition parent c := match c with
 |both_empty=>(zero,zero,zero)
 |fresh=>(zero,node(v 0)(v 1),node(v 0)(v 1))
 |exhausted=>(node(v 2)(v 3),zero,zero)
 |descend=>(node(v 2)(v 3),node(v 0)(v 1),v 4) end.
Definition child c := match c with exhausted=>Some(v 3,zero,zero)|descend=>Some(v 3,v 1,v 4)|_=>None end.
Definition row P (j:named*named*named) := let '(f,e,y):=j in napps P[f;e;y].
Definition bind c := data(arguments c)++match child c with Some j=>[(20,row(v 40)j)]|None=>[] end.
Definition method c := npis(bind c)(row(v 40)(parent c)).
Definition methods := [(40,pred_type)]++List.combine [41;42;43;44](map method clauses).
Definition relation := close(nlams fields(npis methods(atP(v 70)(v 71)(v 72))))eq_refl.
Definition at_ {n}(f e y:Term nat n) := app(app(app(lift_closed relation)f)e)y.
Definition result := close(npis fields(NSort 7))eq_refl.
Theorem ranked : Typed ε relation result.
Proof. Retained.check_term. Qed.
Definition cert j := row(NClosed relation)j.
Definition index c := match c with both_empty=>41|fresh=>42|exhausted=>43|descend=>44 end.
Definition constructor c := close(nlams(data(arguments c)++
 (match child c with Some j=>[(20,cert j)]|None=>[]end)++methods)
 (napps(v(index c))(map v(arguments c)++match child c with Some _=>[napps(v 20)(map(fun x=>v(fst x))methods)]|None=>[]end)))
 (ltac:(destruct c;reflexivity)).
Definition constructor_type c := close(npis(data(arguments c)++
 (match child c with Some j=>[(20,cert j)]|None=>[]end))(cert(parent c)))
 (ltac:(destruct c;reflexivity)).
Theorem constructors c : Typed ε (constructor c)(constructor_type c).
Proof. destruct c;Retained.check_term. Qed.
Print Assumptions original.
Print Assumptions ranked.
Print Assumptions constructors.
