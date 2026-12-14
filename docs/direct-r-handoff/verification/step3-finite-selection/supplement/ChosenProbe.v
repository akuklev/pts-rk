From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Uniform Require Import Language.
From SelectedModel Require Statement Certificate Arithmetic.
From ModelChoice Require Virtual Choice Selected Moves.
From ModelQuery Require World Syntax Binder Compiler Encode Physical.
From ModelData Require Slice Extensional.
From TableHierarchy Require Language.
From ModelPacking Require Registers.
From Algebraic Require Admission Selection.
Import ListNotations FirstOrder FunctionalSyntax.
Module Q := ModelQuery.Syntax.
Local Abbreviation stop := (Virtual.stopped (Choice.law Admission.criterion 18)).
Local Abbreviation hv := (Hw.Syntax.All (Hw.Syntax.All (Theories.hierarchy_formula (Hw.Syntax.Var 0) (Hw.Syntax.Var 1)))).
Definition board {n} G (xs:list(term n)) := World.W n G (Admission.bank xs).

Lemma opened {n} G (b:term n) Z (st:derives G(Virtual.stop (Choice.law Admission.criterion 18)b))
 (use:forall m J (r:Fin n->Fin m),Moves.include G J r -> forall xs,
   Admission.report J (trename r b)xs ->
   derives J (fm (Admission.bank xs) Physical.certificate) ->
   derives J (fm (Admission.bank xs) Slice.validator) ->
   (forall k, derives J (less_equal (numeral k) (nth 0 xs zero))) ->
   derives J (frename r Z)) : derives G Z.
Proof.
 apply (Selection.select G b Z st); intros m J r inc xs report.
 destruct (Admission.certificates J _ xs report) as [_ [gates slices]].
 exact (use m J r inc xs report gates slices (Admission.cofinal J _ xs report)).
Qed.

Lemma relation_from_choice {n} G (b:term n) xs (chosen:Admission.report G b xs)
 p d Z (sc:Q.scoped p d)
 (use:forall j(f:World.move (board G xs) j) r,
   World.proves j(Q.cap j 2 r) -> Binder.represents j p d r ->
   World.proves j(frename(World.ren f)Z)) : derives G Z.
Proof.
 apply (Compiler.run p (board G xs) d Z sc); [exact (proj1(proj2(Admission.certificates G b xs chosen))) | |exact use].
 intros i _; exact (Admission.cofinal G b xs chosen i).
Qed.

Lemma encoding_from_choice {n} G (b:term n) xs (chosen:Admission.report G b xs) rho Z
 (paid:Encode.admitted (board G xs) rho)
 (use:forall j(f:World.move (board G xs) j) e, World.proves j(Q.cap j 1 e) ->
   Q.layout j e (map(trename(World.ren f))rho) -> World.proves j(frename(World.ren f)Z)) : derives G Z.
Proof.
 apply (Encode.run (board G xs) rho Z); [exact (proj1(proj2(Admission.certificates G b xs chosen)))|exact paid| |exact use].
 intros i _; exact (Admission.cofinal G b xs chosen i).
Qed.

Lemma physical_hierarchy :
 @derives 0 [] (implication stop (Statement.assertion Admission.criterion 18
   (Registers.later (TableHierarchy.Language.sentence hv)))).
Proof. exact Selection.hierarchy. Qed.

Lemma same_fields {n} G (a b:term n) xs ys
 (left:derives G(Virtual.stop (Choice.law Admission.criterion 18) a))
 (right:derives G(Virtual.stop (Choice.law Admission.criterion 18) b))
 (x:Admission.report G a xs)(y:Admission.report G b ys) i :
 derives G (equal (nth i xs zero) (nth i ys zero)).
Proof. exact (Selection.unique G a b xs ys left right x y i). Qed.

Print Assumptions opened.
Print Assumptions relation_from_choice.
Print Assumptions encoding_from_choice.
Print Assumptions physical_hierarchy.
Print Assumptions same_fields.
