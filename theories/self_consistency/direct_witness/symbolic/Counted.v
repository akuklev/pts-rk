(** The counterexample loop is exactly the subtraction loop in the
    checker compiler. At the root its dynamically routed observation
    decides the numerical side of Evaluate.counted. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine Retained.
From DirectBinder Require Import Shape.
From DirectAlgebra Require Import Algebra.
From DirectBinary Require Import Evaluate.
From DirectSymbolic Require Import Words Subtree Demand Route Routed Agreement Laws AddressLaws.
Import CommonCodes Core Structural FiniteTables ListNotations.
Local Abbreviation v := NVar.
Theorem physical x y : minus x y=Then (Both y x) strip.
Proof. reflexivity. Qed.
Definition check := close(nlams[(70,Run.C);(71,Shape.gen(v 70));(74,Algebra.C)]
 (napps(NClosed Route.site)[v 70;v 71;NClosed Run.empty;NClosed Shape.leaf;v 74;
 NSort 1;NClosed Top;NClosed(Agreement.constant Bottom)]))eq_refl.
Definition result := close(npis[(70,Run.C);(71,Shape.gen(v 70));(74,Algebra.C)](NSort 1))eq_refl.
Theorem typed : Typed ε check result. Proof. Retained.check_term. Qed.
Definition sampled n w := app(app(app check(Run.quote(num w)))(Shape.provide(num w)))(Algebra.quote(num n)).
Lemma start : let a:=AddressLaws.slot 0 in let b:=AddressLaws.slot 1 in let c:=AddressLaws.slot 2 in
 law(check · a · b · c)(Route.site · a · b · Run.empty · Shape.leaf · c · (literal (@𝓤 nat 0 1)) · Top · (Agreement.constant Bottom)).
Proof. calc. Qed.
Theorem exact n w : sampled n w =ᵝ if Nat.leb n w then Top else Bottom.
Proof.
 pose proof(start 0(fun i=>nth(Run.number i)[Run.quote(num w);Shape.provide(num w);Algebra.quote(num n)]Run.empty)) as E.
 unfold Laws.interpret in E;rewrite !lift_closed_zero in E.
 etransitivity;[exact E|]. etransitivity;[exact(Routed.exact (num w) [] (num n)(𝓤 1) Top (Agreement.constant Bottom))|].
 pose proof(sub_run Head Tail (Machine.fork(num n)(num w)) n w eq_refl eq_refl) as M.
 change(run strip(Machine.fork(num w)(num n))=num(n-w)) in M;rewrite M.
 cbn [pick]. destruct(Nat.leb_spec0 n w).
 - replace (n-w) with 0 by lia;reflexivity.
 - destruct(n-w) as [|k] eqn:N;[lia|]. cbn [num eval].
   etransitivity;[eapply beta_app;[apply beta_contract|reflexivity]|].
   unfold constant,subst;cbn [replace];rewrite replace_lift_closed.
   etransitivity;[apply beta_contract|]. rewrite subst_closed,lift_closed_zero;reflexivity.
Qed.
Theorem compiler t x w n : left x=num w -> run t x=num n ->
 (run(Evaluate.counted t)x=Evaluate.answer n true <-> n<=w) /\
 sampled n w =ᵝ if Nat.leb n w then Top else Bottom.
Proof.
 intros W N;split;[|apply exact]. rewrite(Evaluate.counted_ok t x w n W N).
 destruct(Nat.leb_spec0 n w);split;intro;auto;try discriminate;lia.
Qed.
Print Assumptions physical.
Print Assumptions typed.
Print Assumptions compiler.
