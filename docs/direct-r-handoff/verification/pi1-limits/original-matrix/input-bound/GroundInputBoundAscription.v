From Stdlib Require Import Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels PassMachine.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require FullNATInterpretation.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix.
From Pi1Limits Require GroundBinderInputBound GroundBinderCanonical GroundBinderDecision GroundDegreeShape GroundDegreeMarks
 GroundDegreeWireSize GroundProofMatrix GroundProofArguments.
Import DirectRKernel.Core Structural NegativeLogic Codes FirstOrder.
Unset Implicit Arguments.

Definition body g q : formula 3 :=
 let k:=variable(fsucc(fsucc fzero)) in let period:=variable(fsucc fzero) in let data:=variable fzero in
 implication(Reading.test k period data zero g)(Reading.read k period data zero q).
Theorem counterdiagram phi margin stage:
 let B:=body (Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi) in
 exists (cap:nat) (F:nat->nat), forall top period data:nat,
 ~GroundProofMatrix.truth B(fin_match data(fin_match period(fin_match top(fun _:Fin 0=>0)))) ->
 let limit:=F(Nat.max top (Nat.max period data)) in
 exists t:Term nat 0, Typed ε t(Neg(sentence_translation(universal(universal(universal B))))) /\
 GroundDegreeShape.stamp t<=cap /\ nodes t<=limit /\ exists m,
 GroundDegreeMarks.labels ε t m /\ GroundDegreeMarks.lambda_max m<=S(cap+cap) /\
 code_size(encode_term(full(subject m)))+code_size(encode_term(PassMachine.labels m))
 <=2*(32+4*S(cap+cap)+2*limit)*limit.
Proof. exact(GroundBinderInputBound.original phi margin stage). Qed.
Print Assumptions GroundBinderFoldCost.quantify.
Print Assumptions GroundBinderStatic.priced_denial.
Print Assumptions GroundBinderInputBound.bound.
Print Assumptions GroundBinderInputBound.original.
Print Assumptions counterdiagram.
