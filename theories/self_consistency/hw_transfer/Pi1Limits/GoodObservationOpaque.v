(** The witness at a Boolean classifier can be an arbitrary closed
    annotated PTS term. Only the classifier is inspected. *)
From Stdlib Require Import NArith.NArith.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder.
From Hw Require Theories.
From PTSHw Require HWArithmetic.
From EqualityPatterns Require Standard.
From Pi1Limits Require GoodObservationClash GoodObservationBoolean.
Import FirstOrder.
Local Abbreviation F := GoodObservationBoolean.formula_of.
Local Abbreviation value := GoodObservationBoolean.value.
Unset Implicit Arguments.

Theorem reject a t (ht:DirectRKernel.Core.Typed ε t (sentence_translation (F a)))
 (negative:value a=false) : Theories.Provable Theories.TEA HWArithmetic.falsum.
Proof.
 pose proof (GoodObservationBoolean.signed_proof a) as signed.
 rewrite negative in signed. destruct signed as [refuter hr].
 apply (GoodObservationClash.closed_clash (app refuter t)).
 rewrite <- (DirectRStructural.Structural.lift_closed_zero Codes.Bottom).
 exact (DirectRStructural.Structural.arrow_application _ _ _ _ _ hr ht).
Qed.

Theorem decode a t (ht:DirectRKernel.Core.Typed ε t (sentence_translation (F a))) : value a=true.
Proof.
 destruct (value a) eqn:bit;[reflexivity|].
 exfalso. exact (Standard.sound _ (reject a t ht bit) (fun _=>0%N) eq_refl).
Qed.

Theorem exact_classifier a :
 DirectRKernel.Core.Realizes (sentence_translation (F a)) <-> value a=true.
Proof.
 split;[intros [t ht];exact (decode a t ht)|].
 intro eq. pose proof (GoodObservationBoolean.signed_proof a) as pos.
 now rewrite eq in pos.
Qed.
Print Assumptions reject.
Print Assumptions exact_classifier.
