(** Evaluate a finite transition table on the existing generated Church
    tree. The bare Church tree cannot take its selector carrier directly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural
 DirectRFiniteTables DirectRBinaryTables.
From DirectWitness Require Import Run Machine Retained.
From DirectBinder Require Import Shape.
Import Core CommonCodes Structural FiniteTables BinaryTables ListNotations.
Local Abbreviation v := NVar.
Definition dummy := Arrow Run.cell Run.cell.
Definition unit := lam Run.cell V0.
Definition state := nArrow (NClosed dummy) (v 100).
Definition motive := NLam 90 Run.C state.
Definition start := NLam 91 (NClosed dummy)(v 101).
Definition transition := nlams [(0,Run.C);(1,Run.C);(2,state);(3,state);(91,NClosed dummy)]
 (napps(v 102)[NApp(v 2)(v 91);NApp(v 3)(v 91)]).
Definition params := [(100,NSort 1);(101,v 100);(102,nArrow(v 100)(nArrow(v 100)(v 100)));
 (103,Run.C);(104,Shape.gen(v 103))].
Definition worker := close (nlams params (napps(v 104)[motive;start;transition;NClosed unit])) eq_refl.
Definition worker_type := close (npis params (v 100)) eq_refl.
Lemma typed : Typed ε worker worker_type.
Proof. Retained.check_term. Qed.

Definition run_at {n} (s z f x g:Term nat n) :=
 app(app(app(app(app(lift_closed worker)s)z)f)x)g.
Definition fork_at {n} (x y gx gy:Term nat n) :=
 app(app(app(app(lift_closed Shape.branch)x)y)gx)gy.
Definition symbolize i := match assemble(v i)(seq 0 7) with Some t=>t |None=>@𝓤 nat 7 0 end.
Lemma fork_beta :
 let t:=symbolize in
 run_at(t 0)(t 1)(t 2)(Run.combine(t 3)(t 4))(fork_at(t 3)(t 4)(t 5)(t 6)) =ᵝ
 app(app(t 2)(run_at(t 0)(t 1)(t 2)(t 3)(t 5)))(run_at(t 0)(t 1)(t 2)(t 4)(t 6)).
Proof. apply (HeadConversionCheck.compare_sound 512);vm_compute;reflexivity. Qed.
Lemma leaf_beta :
 let t:=symbolize in run_at(t 0)(t 1)(t 2)(lift_closed Run.empty)(lift_closed Shape.leaf) =ᵝ t 1.
Proof. apply (HeadConversionCheck.compare_sound 512);vm_compute;reflexivity. Qed.
Fixpoint compute (z:nat)(f:nat->nat->nat)t := match t with
 | tip=>z |fork x y=>f(compute z f x)(compute z f y) end.
Definition state_at q z f t :=
 run_at (selector_type q)(point q z)(binary_table q f)(Run.quote t)(Shape.provide t).
Lemma within q z f t : z<q -> (forall i j,i<q->j<q->f i j<q) -> compute z f t<q.
Proof. induction t;cbn;auto. Qed.
Theorem computed q z f t : z<q -> (forall i j,i<q->j<q->f i j<q) ->
 state_at q z f t =ᵝ point q (compute z f t).
Proof.
 intros Z bound. induction t as [|x X y Y].
 - pose (xs:=[@selector_type q 0;point q z;binary_table q f]).
   pose proof (replace_equiv (fun i=>nth (Run.number i) xs Run.empty) _ _ leaf_beta) as H.
   unfold run_at in H; structural_substitution_in H. exact H.
 - pose (xs:=[@selector_type q 0;point q z;binary_table q f;Run.quote x;Run.quote y;Shape.provide x;Shape.provide y]).
   pose proof (replace_equiv (fun i=>nth (Run.number i) xs Run.empty) _ _ fork_beta) as H.
   unfold run_at,Run.combine,fork_at in H;structural_substitution_in H.
   etransitivity;[exact H|].
   etransitivity;[exact (beta_app (beta_app (beta_refl (binary_table q f)) X) Y)|].
   apply binary_table_action;apply within;assumption.
Qed.
Lemma no_raw_state q :
 forall T, ~Typed (ε & Run.cell) (app V0 (selector_type(S q))) T.
Proof.
 intros T bad;apply app_inversion in bad as [A [B [F [S0 _]]]].
 apply var_inversion in F. apply equiv_Π_inversion in F as [E _].
 change (A =ᵝ 𝓤 0) in E.
 assert (fixed:Typed (ε & Run.cell) (selector_type(S q)) (𝓤 0)).
 { eapply tConv;[exact S0|apply tU|exact E]. }
 pose proof (uniqueness_of_typing _ _ _ _ (selector_type_formation (S q)(ε & Run.cell)) fixed) as H.
 apply equiv_𝓤_inversion in H;discriminate.
Qed.
Print Assumptions typed.
Print Assumptions computed.
Print Assumptions no_raw_state.
