(** Decide a closed propositional classifier built over the guarded law.
    A false evaluation constructs a *typed refuter* for every opaque proof
    at that classifier, and then a fixed-degree EA contradiction. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder
 DirectRFunctionalSyntax DirectRFunctionalDeduction.
From Pi1Limits Require GoodObservation.
Import ListNotations FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Inductive tree := good | bot | arrow (a b:tree) | meet (a b:tree) | join (a b:tree).
Fixpoint formula_of a : formula 0 :=
 match a with good=>GoodObservation.law | bot=>falsity
 | arrow l r=>implication (formula_of l) (formula_of r)
 | meet l r=>conjunction (formula_of l) (formula_of r)
 | join l r=>disjunction (formula_of l) (formula_of r) end.
Fixpoint value a :=
 match a with good=>true | bot=>false | arrow l r=>implb (value l) (value r)
 | meet l r=>andb (value l) (value r) | join l r=>orb (value l) (value r) end.
Definition signed (b:bool) (p:formula 0) := if b then p else neg p.

Local Lemma lift G p a (d:@derives 0 G p) : derives (a::G) p.
Proof. eapply weakening;[exact d|intros q h;right;exact h]. Qed.
Local Lemma explode G p (d:@derives 0 G falsity) : derives G p.
Proof. apply classical,implication_intro,lift,d. Qed.

Theorem table a : derives [GoodObservation.law] (signed (value a) (formula_of a)).
Proof.
 induction a as [| |a l b r|a l b r|a l b r];cbn [value formula_of].
 { apply hypothesis;left;reflexivity. }
 { apply implication_intro,hypothesis;left;reflexivity. }
 all: destruct (value a), (value b);cbn [signed implb neg andb orb] in *.
 - apply implication_intro,lift,r.
 - apply implication_intro. eapply implication_elim;[apply lift,r|].
   eapply implication_elim;[apply hypothesis;left;reflexivity|apply lift,l].
 - apply implication_intro,lift,r.
 - apply implication_intro,explode. eapply implication_elim;[apply lift,l|apply hypothesis;left;reflexivity].
 - apply conjunction_intro;assumption.
 - apply implication_intro. eapply implication_elim;[apply lift,r|].
   eapply conjunction_right. apply hypothesis;left;reflexivity.
 - apply implication_intro. eapply implication_elim;[apply lift,l|].
   eapply conjunction_left. apply hypothesis;left;reflexivity.
 - apply implication_intro. eapply implication_elim;[apply lift,l|].
   eapply conjunction_left. apply hypothesis;left;reflexivity.
 - apply disjunction_left,l.
 - apply disjunction_left,l.
 - apply disjunction_right,r.
 - apply implication_intro. eapply disjunction_elim with (A:=formula_of a) (B:=formula_of b).
   + apply hypothesis;left;reflexivity.
   + eapply implication_elim;[apply lift,lift,l|apply hypothesis;left;reflexivity].
   + eapply implication_elim;[apply lift,lift,r|apply hypothesis;left;reflexivity].
Qed.

Theorem signed_proof a : DirectRKernel.Core.Realizes (sentence_translation (signed (value a) (formula_of a))).
Proof.
 exact (FunctionalDeduction.preservation _ _ (table a) 0 ε
 (fun i:Fin 0=>match i with end) (fun i=>match i with end) (fun i=>match i with end)
 ltac:(intros p [<-|[]];exact GoodObservation.realized)).
Qed.
Print Assumptions signed_proof.
