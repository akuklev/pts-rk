From Stdlib Require Import Arith.PeanoNat Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From ModelQuery Require Physical.
From ModelData Require Table Slice SliceSeed.
From ModelTruth Require Algebra AlgebraSeed Arrows.
From SelectedBasis Require Standard.
Import FirstOrder FunctionalSyntax.

Lemma composed_at_every_width d s :
 proves (AlgebraSeed.seed d s)
   (within 30 (V 2) (witness 32 (V 2) (Algebra.composed 30 32))).
Proof. intros n G; apply Algebra.run, AlgebraSeed.ground. Qed.

Lemma standard_slice_rows k s :
 (forall i, i < 5 -> SliceSeed.standard k s i = AlgebraSeed.seed (Table.top k) s i) /\
 proves (SliceSeed.standard k s) Slice.validator.
Proof. split; [apply SliceSeed.shared | apply SliceSeed.at_algebra]. Qed.

Lemma standard_connectives k s :
 Validation.holds (Standard.bank k s) Physical.basis /\
 proves (Standard.bank k s) Physical.arrows.
Proof.
 split; [apply Standard.basis |].
 apply (Arrows.ground (Table.top k) (S s)); intros i low.
 destruct i as [|[|[|[|[|i]]]]]; try reflexivity; lia.
Qed.

Print Assumptions composed_at_every_width.
Print Assumptions standard_slice_rows.
Print Assumptions standard_connectives.
