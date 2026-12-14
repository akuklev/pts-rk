(** Fix the degree and instruction budget before receiving any countertriple.
    The key estimate still includes the hidden fields of the particular
    derivation, and its arithmetic table room is chosen for that derivation. *)
From Stdlib Require Import Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax.
From CutTransfer Require Prefix.
From Hw Require FullNATInterpretation.
From FiniteReflection Require Reading.
From Pi1Limits Require GroundBinderCanonical GroundBinderInputBound GroundDegreeReceipt
 GroundProofMatrix GroundProofDiagram GroundDegreeShape.
Import DirectRKernel.Core Structural Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Theorem quote phi margin stage:
 let K:=sentence_translation(Reading.close(Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi)) in
 exists cap (F:nat->nat),forall top period data,
 ~GroundProofMatrix.truth(GroundBinderCanonical.matrix phi margin stage)(GroundProofDiagram.coords top period data) ->
 let N:=F(Nat.max top(Nat.max period data)) in
 exists t,Typed ε t(Neg K) /\ nodes t<=N /\ GroundDegreeShape.stamp t<=cap /\
 GroundDegreeReceipt.receipt t (Neg K) (S(cap+cap)) N.
Proof.
 intros K;destruct(GroundBinderInputBound.original phi margin stage)as[c [F result]].
 exists c,F;intros top period data bad N.
 destruct(result top period data bad)as[t [ty [bound [size wires]]]].
 exists t;split;[exact ty|];split;[exact size|];split;[exact bound|].
 exact(GroundDegreeReceipt.compile t (Neg K)c N ty bound size).
Qed.
Print Assumptions quote.
