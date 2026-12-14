(** Admission at the exact physical score, with all nine following fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From ModelChoice Require Selected.
From ModelPacking Require Registers Reflection.
From ModelData Require HierarchySeed.
From SelectedModel Require Certificate.
From OrdinalTable Require Check.
From SeparationTest Require OrdinalRows Geometry Chain.
Import ListNotations FirstOrder FunctionalSyntax.

Definition fields k := map (OrdinalRows.tuple k) (seq 0 10).
Lemma physical k i : Selected.ground_env (fields k) i = OrdinalRows.tuple k i.
Proof. do 10 (destruct i as [|i];[reflexivity|]);destruct i;reflexivity. Qed.

Theorem validated k : Validation.holds (OrdinalRows.tuple k) Certificate.check.
Proof.
 split.
 - apply(proj2 (Registers.native Certificate.geometry (OrdinalRows.tuple k) (OrdinalRows.env k) (fun _=>eq_refl))).
   split;[apply Geometry.hierarchy|apply Geometry.antisym].
 - apply (Chain.validated k);reflexivity.
Qed.

Theorem checked k : proves (OrdinalRows.tuple k) Certificate.check.
Proof.
 intros n G;apply conjunction_intro.
 - change(derives G(fm(names(OrdinalRows.tuple k))(Registers.later Certificate.geometry))).
   rewrite (Registers.formula_at _ n _ (names(OrdinalRows.env k)) (fun _=>eq_refl)).
   apply conjunction_intro.
   + exact(proj1(Reflection.ground _ HierarchySeed.bounded_validator _) (Geometry.hierarchy k) n G).
   + exact(proj1(Reflection.ground _ (HierarchySeed.bounded_query _) _) (Geometry.antisym k) n G).
 - exact(proj1(Reflection.ground _ OrdinalTable.Check.bounded _) (proj2(validated k)) n G).
Qed.
Theorem named k : length(fields k)=10 /\ Selected.ground_env(fields k)0=k /\
 proves (Selected.ground_env(fields k)) Certificate.check.
Proof.
 split;[reflexivity|split;[reflexivity|]].
 intros n G;erewrite fm_ext;[exact(checked k n G)|intro i;unfold names;now rewrite physical].
Qed.
Print Assumptions validated.
Print Assumptions checked.
Print Assumptions named.
