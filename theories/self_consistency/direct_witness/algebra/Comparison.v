(** Evaluate an algebra-first proof in the original syntax algebra.
    The rank-five reading lifts each old motive pointwise by a function
    with one fixed inhabited domain, then applies the result to empty. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Graph Machine Run Retained.
From DirectBinary Require Import Standard.
From DirectAlgebra Require Import Algebra.
Import ListNotations Core CommonCodes Structural.
Local Abbreviation v := NVar.
Definition raw := map NClosed [Run.cell;Run.empty;Run.node_term].
Definition lower {n}(x:Term nat n) :=
 app(app(app x (lift_closed Run.cell))(lift_closed Run.empty))(lift_closed Run.node_term).
Definition wrap k t := match k with shallow=>t|implications=>NLam 96 Algebra.C t end.
Definition force k t := match k with shallow=>t|implications=>NApp t (NClosed Algebra.empty) end.
Definition pad k t := match k with shallow=>t|implications=>nArrow Algebra.C t end.
Definition motive k := NLam 95 Run.C (pad k (NApp(v 30)(v 95))).
Definition handler k r :=
 let args:=Run.data_args r ++ List.combine(Run.hypotheses r)
           (map(fun p=>pad k (Run.judgment p))(earlier(schema r))) in
 nlams args (wrap k (napps(v(ntag r))(map v(Run.args r) ++ map(fun i=>force k(v i))(Run.hypotheses r)))).
Definition reader k := close(nlams ([(70,Algebra.C);(71,NApp(NClosed(Algebra.relation k))(v 70))]++Run.cases)
 (force k(napps(v 71)(raw++[motive k]++map(handler k)ops)))) (ltac:(destruct k;reflexivity)).
Definition reader_type k := Π Algebra.cell
 (Arrow(Algebra.at_row k V0)(Run.proof_at(lower V0))).
Theorem typed k : Typed ε (reader k) (reader_type k).
Proof. destruct k;Retained.check_term. Qed.

Definition open_node := Run.compile_open (napps (napps(NClosed Algebra.fork_term)[v 0;v 1])raw).
Definition read_node := Run.compile_open (Run.nodeN(napps(v 0)raw)(napps(v 1)raw)).
Lemma on_node : open_node =ᵝ read_node.
Proof. apply(HeadConversionCheck.compare_sound 128);vm_compute;reflexivity. Qed.
Lemma lowering (x y:closed_term) : lower(Algebra.join x y) =ᵝ Run.combine(lower x)(lower y).
Proof.
 pose (env:=fun i:Fin 7=>nth(Run.number i)[x;y]Run.empty).
 pose proof(replace_equiv env _ _ on_node) as E.
 change (replace env (lower(Algebra.join(Run.variable 0)(Run.variable 1))) =ᵝ
         replace env (Run.combine(lower(Run.variable 0))(lower(Run.variable 1)))) in E.
 unfold lower,Algebra.join,Run.combine in *;repeat rewrite replace_application in E;
 repeat rewrite replace_lift_closed in E;exact E.
Qed.
Theorem ground t : lower(Algebra.quote t) =ᵝ Run.quote t.
Proof.
 induction t;[apply (HeadConversionCheck.compare_sound 128);vm_compute;reflexivity|].
 cbn [Algebra.quote Run.quote]. etransitivity;[apply lowering|].
 apply beta_app;[apply beta_app;[reflexivity|exact IHt1]|exact IHt2].
Qed.
Definition from_row k j : {f:closed_term|Typed ε f
 (Arrow(Algebra.at_row k(Algebra.quote j))(Run.proof_at(Run.quote j)))}.
Proof.
 exists(app(reader k)(Algebra.quote j)). pose proof(tApp(typed k)(Algebra.quote_typed j)) as T.
 unfold reader_type in T;rewrite subst_arrow in T;unfold Algebra.at_row, Run.proof_at,lower in T;
 repeat rewrite subst_app in T;repeat rewrite subst_closed in T;repeat rewrite subst_V0 in T.
 eapply tConv;[exact T|eapply Standard.arrow_sorted;unfold Algebra.at_row,Run.proof_at;
    rewrite lift_closed_zero;eapply arrow_application;[apply Algebra.ranked|apply Algebra.quote_typed|apply Run.family_typed|apply Run.quote_typed]|].
 apply arrow_beta;[reflexivity|apply beta_app;[reflexivity|apply ground]].
Defined.
Print Assumptions typed.
Print Assumptions ground.
Print Assumptions from_row.
