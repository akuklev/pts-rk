From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticCallSyntax ReadbackTreeCodeEnvelope.
From ManuscriptElaborationCost Require Import TaggedPrice.
From ManuscriptPricedSubstitution Require Import Certificate Serialization WrittenSize.
From Interpretation_of_R Require Import DirectRKernel.
From Interpretation_of_R.functional Require Import DirectRCodes.
From Pi1Limits Require Import FixedDegreeQuoteRoom FixedDegreeQuoteTyping FixedDegreeQuoteCap FixedDegreeQuote
 FixedDegreeQuoteRanks GroundDegreeSkeleton GroundDegreeElaboration GroundDegree GroundDegreeMarks GroundDegreeShape
 GroundDegreeBoundedRealizer GroundDegreeBoundedSize GroundDegreeBoundedResult GroundDegreeCounter
 GroundDegreeWireSize GroundDegreeRawFamilies GroundDegreeObservation GroundDegreeChallenge.
Import Codes RankEstimate.
Unset Implicit Arguments.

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

From Pi1Limits Require GroundBinderQuotation GroundDegreeReceipt.
Theorem counterdiagram phi margin stage:
 let B:=body (Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi) in
 let classifier:=Neg(sentence_translation(universal(universal(universal B)))) in
 exists (cap:nat) (F:nat->nat), forall top period data:nat,
 ~GroundProofMatrix.truth B(fin_match data(fin_match period(fin_match top(fun _:Fin 0=>0)))) ->
 let size:=F(Nat.max top (Nat.max period data)) in let d:=S(cap+cap) in
 exists t:Term nat 0, Typed ε t classifier /\ nodes t<=size /\ GroundDegreeShape.stamp t<=cap /\
 exists (a:FixedDegreeQuote.argument t classifier) (room:nat),
 let j:=FixedDegreeQuote.six _ _ a in let m:=ActiveLabels.select j in
 GroundDegreeMarks.labels ε t m /\ FixedDegreeQuote.stamp j<=d /\
 levels j<=d /\ instructions j<=2*size /\
 ArithmeticTreeCodes.encode(Serialization.written j)<GroundDegreeReceipt.key_limit d size (hidden j) /\
 volume m<=GroundDegreeWireSize.budget d size /\
 let bound:=ReadbackTreeCodeEnvelope.envelope(GroundDegreeWireSize.budget d size) in
 ArithmeticTreeCodes.encode(encode_term(full(ActiveLabels.subject m)))<bound /\
 ArithmeticTreeCodes.encode(encode_term(PassMachine.labels m))<bound /\
 Logic.inhabited(forall G b,derives G(Bank.models b)->widths G b(ArithmeticTreeCodes.numeral room)->
                      derives G(FixedDegreeQuote.packet j d b)).


Proof. exact(GroundBinderQuotation.quote phi margin stage). Qed.
Print Assumptions GroundDegreeReceipt.compile.
Print Assumptions GroundDegreeReceipt.equality.
Print Assumptions GroundDegreeReceipt.bounded.
Print Assumptions GroundBinderQuotation.quote.
Print Assumptions counterdiagram.
