(** The counted operation exposes the same value it compares. The test
    takes the generators of the two supplied fields, including junk trees. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing DefEq AbstractRewriting Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine.
From DirectBinder Require Import Shape.
From DirectBinary Require Import Evaluate Standard.
From DirectAlgebra Require Import Algebra Raise.
From DirectSymbolic Require Import Words Subtree Demand Routed Counted Laws AddressLaws Agreement.
From DirectSubtraction Require Import Lockstep Refute.
Import ListNotations Core CommonCodes Structural FiniteTables.
Infix "∙" := app (at level 29, left associativity).
Definition test {n} (b gb v gv:Term nat n) :=
 lift_closed Counted.check ∙ b ∙ gb ∙ Raise.promote v gv.
Definition checked b v := @test 0 (Run.quote b)(Shape.provide b)(Run.quote v)(Shape.provide v).
Definition decision b v := Nat.leb (count v)(count b).
Lemma root_test t : @Subtree.eval 0 (lift_closed Top)(lift_closed(Agreement.constant Bottom)) t
 =ᵝ if t then Top else Bottom.
Proof.
 destruct t; [reflexivity|].
 cbn [Subtree.eval]. rewrite !lift_closed_zero.
 etransitivity;[eapply beta_app;[apply beta_contract|reflexivity]|].
 unfold Agreement.constant,subst;cbn [replace];rewrite replace_lift_closed.
 etransitivity;[apply beta_contract|]. rewrite subst_closed,lift_closed_zero;reflexivity.
Qed.
Theorem exact b v : checked b v =ᵝ if decision b v then Top else Bottom.
Proof.
 unfold checked,test;rewrite lift_closed_zero.
 etransitivity;[exact (beta_app (beta_refl _) (Raise.canonical v))|].
 pose proof(Counted.start 0(fun i=>nth(Run.number i)[Run.quote b;Shape.provide b;Algebra.quote v]Run.empty)) as E.
 unfold Laws.interpret in E;rewrite !lift_closed_zero in E.
 etransitivity;[exact E|]. etransitivity;[exact(Routed.exact b [] v (𝓤 1) Top (Agreement.constant Bottom))|].
 change (Subtree.eval Top (Agreement.constant Bottom)(run strip(Machine.fork b v)) =ᵝ if decision b v then Top else Bottom).
 rewrite <-Lockstep.original. pose proof(Refute.drop_count b v) as L.
 unfold decision;destruct(Lockstep.drop b v);cbn [count] in L.
 - rewrite (proj2 (Nat.leb_le (count v) (count b)) (ltac:(lia)));reflexivity.
 - rewrite (proj2 (Nat.leb_gt (count v) (count b)) (ltac:(lia)));apply root_test.
Qed.
Lemma invert t : run (Loop Machine.one Nil)(Machine.fork t tip) = match t with tip=>num 1|Machine.fork _ _=>tip end.
Proof. destruct t;reflexivity. Qed.
Theorem counted t x : let v:=run t x in
 run(Evaluate.counted t)x=Machine.fork v(num(encode_bool(decision (Machine.left x)v))).
Proof.
 cbv zeta. change (Machine.fork (run t x)
 (run (Loop Machine.one Nil)(Machine.fork(run strip(Machine.fork(Machine.left x)(run t x)))tip))=Machine.fork (run t x)(num(encode_bool(decision(Machine.left x)(run t x))))).
 rewrite invert,<-Lockstep.original. pose proof(Refute.drop_count (Machine.left x)(run t x)) as L.
 unfold decision; destruct(Lockstep.drop (Machine.left x)(run t x));cbn [count] in L.
 - rewrite (proj2 (Nat.leb_le (count(run t x)) (count(Machine.left x))) (ltac:(lia)));reflexivity.
 - rewrite (proj2 (Nat.leb_gt (count(run t x)) (count(Machine.left x))) (ltac:(lia)));reflexivity.
Qed.
Print Assumptions exact.
Print Assumptions counted.
Definition data := [(0,Run.C);(1,Shape.gen(NVar 0));(2,Run.C);(3,Shape.gen(NVar 2))].
Definition term := close(nlams data(napps(NClosed Counted.check)
 [NVar 0;NVar 1;napps(NClosed Raise.term)[NVar 2;NVar 3]]))eq_refl.
Definition signature := close(npis data(NSort 1))eq_refl.
Lemma typed : Typed ε term signature. Proof. Retained.check_term. Qed.
Definition use b v := term ∙ Run.quote b ∙ Shape.provide b ∙ Run.quote v ∙ Shape.provide v.
Lemma applied : law(term · AddressLaws.slot 0 · AddressLaws.slot 1 · AddressLaws.slot 2 · AddressLaws.slot 3)
 (Counted.check · AddressLaws.slot 0 · AddressLaws.slot 1 · (Raise.term · AddressLaws.slot 2 · AddressLaws.slot 3)).
Proof. calc. Qed.
Lemma value b v : use b v =ᵝ if decision b v then Top else Bottom.
Proof.
 pose proof(applied 0(fun i=>nth(Run.number i)[Run.quote b;Shape.provide b;Run.quote v;Shape.provide v]Run.empty)) as E.
 unfold interpret in E;rewrite !lift_closed_zero in E.
 etransitivity;[exact E|apply exact].
Qed.
Definition sign {n} (ok:bool)(t:Term nat n) := if ok then t else Arrow t(lift_closed Bottom).
Lemma sorted b v : Typed ε (use b v)(𝓤 1).
Proof.
 pose proof(tApp typed (Run.quote_typed b)) as A;cbn [signature] in A.
 change(Typed ε (term ∙ Run.quote b) (Π (Shape.G(Run.quote b))(Π (lift_closed Run.cell)(Arrow(Shape.G V0)(𝓤 1))))) in A.
 pose proof(tApp A (Shape.provided b)) as B.
 change(Typed ε (term ∙ Run.quote b ∙ Shape.provide b) (Π Run.cell(Arrow(Shape.G V0)(𝓤 1)))) in B.
 pose proof(tApp B (Run.quote_typed v)) as C.
 rewrite subst_arrow in C. unfold Shape.G in C;rewrite subst_app,subst_closed,subst_V0,lift_closed_zero in C.
 exact(arrow_application _ _ _ _ _ C (Shape.provided v)).
Qed.
Definition witness ok := if ok:bool then top_proof else Refute.identity.
Lemma supplies b v : Typed ε (witness(decision b v))(sign(decision b v)(use b v)).
Proof.
 pose proof(value b v) as E. unfold witness,sign;rewrite lift_closed_zero.
 destruct(decision b v).
 - eapply tConv;[apply top_inhabited|apply sorted|symmetry;exact E].
 - eapply tConv;[exact(proj2(proj2(Refute.arguments true 0)))|eapply Standard.arrow_sorted;[apply sorted|apply Standard.bottom_sorted]|].
   apply arrow_beta;[symmetry;exact E|reflexivity].
Qed.
Print Assumptions typed.
Print Assumptions supplies.
