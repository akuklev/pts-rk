From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require FullNATInterpretation.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix.
From Pi1Reflection Require DiagramMatrix.
From Pi1Limits Require GroundEmitRules GroundProofRanks GroundProofDiagram GroundProofMatrix.
From Stdlib Require Import Lists.List.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Definition for_all_inputs phi m b : {k : nat & forall x c data,
  ~GroundProofMatrix.truth (DiagramMatrix.body (Prefix.stage b) (FullNATInterpretation.full_nat_translation m phi))
     (GroundProofDiagram.coords x c data) ->
  {d : @GroundEmitRules.derives 0 [] (neg (Reading.close (Prefix.stage b) (FullNATInterpretation.full_nat_translation m phi))) |
     GroundProofRanks.peak d <= k}}.
Proof.
 exists (GroundProofDiagram.ceiling (Prefix.stage b) (FullNATInterpretation.full_nat_translation m phi)).
 exact (GroundProofDiagram.canonical phi m b).
Defined.
Lemma authentic phi m b x c data (reject:~GroundProofMatrix.truth
   (DiagramMatrix.body (Prefix.stage b) (FullNATInterpretation.full_nat_translation m phi)) (GroundProofDiagram.coords x c data)):
 @FunctionalSyntax.derives 0 [] (neg (Reading.close (Prefix.stage b) (FullNATInterpretation.full_nat_translation m phi))).
Proof. exact(GroundEmitRules.replay(proj1_sig(projT2(for_all_inputs phi m b) x c data reject))). Qed.
Print Assumptions for_all_inputs.
Print Assumptions authentic.
