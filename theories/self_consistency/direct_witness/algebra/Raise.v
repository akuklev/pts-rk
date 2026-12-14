(** Structural generation from the previous classifier produces precisely
    the tree used in the higher-carrier observation. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Retained.
From DirectBinder Require Import Shape.
From DirectAlgebra Require Import Algebra.
Import ListNotations Core CommonCodes Structural.
Local Abbreviation v := NVar.
Definition motive := NLam 98 Run.C Algebra.C.
Definition step := nlams [(0,Run.C);(1,Run.C);(2,Algebra.C);(3,Algebra.C)]
 (napps(NClosed Algebra.fork_term)[v 2;v 3]).
Definition term := close(nlams[(0,Run.C);(1,Shape.gen(v 0))](napps(v 1)[motive;NClosed Algebra.empty;step])) eq_refl.
Definition result := Π Run.cell (Arrow (Shape.G V0)(lift_closed Algebra.cell)).
Theorem typed : Typed ε term result. Proof. Retained.check_term. Qed.
Definition promote {n} (x g:Term nat n) := app(app(lift_closed term)x)g.
Definition left := Run.compile_open(napps(NClosed term)
 [Run.nodeN(v 0)(v 1);napps(NClosed Shape.branch)(map v [0;1;2;3])]).
Definition right := Run.compile_open(napps(NClosed Algebra.fork_term)
 [napps(NClosed term)[v 0;v 2];napps(NClosed term)[v 1;v 3]]).
Lemma natural_node : left =ᵝ right.
Proof. apply(HeadConversionCheck.compare_sound 128);vm_compute;reflexivity. Qed.
Theorem canonical t : promote(Run.quote t)(Shape.provide t) =ᵝ Algebra.quote t.
Proof.
 induction t;[apply (HeadConversionCheck.compare_sound 128);vm_compute;reflexivity|].
 set (env:=fun i:Fin 7=>nth (Run.number i)
 [Run.quote t1;Run.quote t2;Shape.provide t1;Shape.provide t2] Run.empty).
 pose proof(replace_equiv env _ _ natural_node) as E.
 change (replace env (promote(Run.combine(Run.variable 0)(Run.variable 1))
 (app(app(app(app(lift_closed Shape.branch)(Run.variable 0))(Run.variable 1))(Run.variable 2))(Run.variable 3))) =ᵝ
 replace env (Algebra.join(promote(Run.variable 0)(Run.variable 2))(promote(Run.variable 1)(Run.variable 3)))) in E.
 unfold promote,Run.combine,Algebra.join in E. repeat rewrite replace_application in E;
 repeat rewrite replace_lift_closed in E. cbn [Algebra.quote];etransitivity;[exact E|].
 apply beta_app;[apply beta_app;[reflexivity|exact IHt1]|exact IHt2].
Qed.
Print Assumptions typed.
Print Assumptions canonical.
