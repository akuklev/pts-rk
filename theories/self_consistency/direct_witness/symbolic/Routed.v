From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine.
From DirectBinder Require Import Shape.
From DirectAlgebra Require Import Algebra.
From DirectBinary Require Import Parse.
From DirectSymbolic Require Import Words Laws Subtree Address AddressLaws Route Demand.
Import CommonCodes Core Structural FiniteTables ListNotations.
Local Abbreviation a := (AddressLaws.slot 0).
Local Abbreviation b := (AddressLaws.slot 1).
Local Abbreviation c := (AddressLaws.slot 2).
Local Abbreviation d := (AddressLaws.slot 3).
Local Abbreviation e := (AddressLaws.slot 4).
Local Abbreviation f := (AddressLaws.slot 5).
Local Abbreviation node x y := (Run.node_term · x · y).
Local Abbreviation gen l r p q := (Shape.branch · l · r · p · q).
Local Abbreviation nil := (literal Run.empty).
Local Abbreviation leaf := (literal Shape.leaf).
Local Abbreviation one := (literal (Run.quote(num 1))).
Local Abbreviation gone := (literal (Shape.provide(num 1))).
Local Abbreviation empty_at x := (Route.path · nil · x).
Local Abbreviation empty_gen x g := (Route.provide · nil · leaf · x · g).
Lemma nil0 : law(empty_at nil) nil. Proof. calc. Qed.
Lemma nilG : law(empty_gen nil leaf) leaf. Proof. calc. Qed.
Lemma nilS : law(empty_at(node a b))(node(empty_at a)(empty_at b)). Proof. calc. Qed.
Lemma nilGS : law(empty_gen(node a b)(gen a b c d))(gen(empty_at a)(empty_at b)(empty_gen a c)(empty_gen b d)).
Proof. calc. Qed.
Lemma forkS : law(Route.path · (node a b) · e)(node one(Route.path · b · e)). Proof. calc. Qed.
Lemma forkGS : law(Route.provide · (node a b) · (gen a b c d) · e · f)
 (gen one(Route.path · b · e) gone (Route.provide · b · d · e · f)). Proof. calc. Qed.
Definition out f p := app(app Route.path(Run.quote f))(Run.quote p).
Definition witness f p := app(app(app(app Route.provide(Run.quote f))(Shape.provide f))(Run.quote p))(Shape.provide p).
Local Ltac use_law L xs := let K:=fresh in
 pose proof(L 0(fun i=>nth(Run.number i)xs Run.empty)) as K;unfold Laws.interpret in K;
 rewrite !lift_closed_zero in K;exact K.
Lemma empty_exact t : out tip t =ᵝ Run.quote t /\ witness tip t =ᵝ Shape.provide t.
Proof.
 induction t as [|l [L PL] r [R PR]].
 - split;[use_law nil0 (@Datatypes.nil closed_term)|use_law nilG (@Datatypes.nil closed_term)].
 - split.
   + etransitivity;[use_law nilS [Run.quote l;Run.quote r]|].
     cbn [Run.quote];unfold Run.combine;rewrite lift_closed_zero.
     exact(beta_app(beta_app(beta_refl _)L)R).
   + etransitivity;[use_law nilGS [Run.quote l;Run.quote r;Shape.provide l;Shape.provide r]|].
     exact (beta_app(beta_app(beta_app(beta_app(beta_refl _)L)R)PL)PR).
Qed.
Theorem path_and_generator f p : out f(Parse.bits p)=ᵝ word(required f p) /\
 witness f(Parse.bits p)=ᵝ Words.generated(required f p).
Proof.
 induction f as [|l _ r [R PR]];[apply empty_exact|]. split.
 - etransitivity;[use_law forkS [Run.quote l;Run.quote r;Shape.provide l;Shape.provide r;word p]|].
   cbn [required count repeat List.app];unfold word;cbn [Parse.bits Dictionary.sequence Run.quote];unfold Run.combine;rewrite lift_closed_zero.
   exact(beta_app(beta_refl _)R).
 - etransitivity;[use_law forkGS [Run.quote l;Run.quote r;Shape.provide l;Shape.provide r;word p;Words.generated p]|].
   exact(beta_app(beta_app(beta_app(beta_refl _)R)(beta_refl _))PR).
Qed.
Lemma select : law(Route.site · a · b · c · d · e)
 (Address.read · (Route.path · a · c) · (Route.provide · a · b · c · d) · e). Proof. calc. Qed.
Infix "∙" := app (at level 29, left associativity).
Theorem exact f p t (X z h:closed_term) :
 Route.site ∙ Run.quote f ∙ Shape.provide f ∙ word p ∙ Words.generated p ∙ Algebra.quote t ∙ X ∙ z ∙ h
 =ᵝ Subtree.eval z h(pick p(run strip(Machine.fork f t))).
Proof.
 destruct(path_and_generator f p) as [P C];rewrite Demand.route.
 pose proof(Subtree.selected X z h(required f p)t) as S;rewrite !lift_closed_zero in S.
 etransitivity;[|exact S]. do 3 (apply beta_app;[|reflexivity]).
 etransitivity;[use_law select [Run.quote f;Shape.provide f;word p;Words.generated p;Algebra.quote t]|].
 exact(beta_app(beta_app(beta_app(beta_refl _)P)C)(beta_refl _)).
Qed.
Print Assumptions path_and_generator.
Print Assumptions exact.
