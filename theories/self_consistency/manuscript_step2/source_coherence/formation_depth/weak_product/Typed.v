(** Literal original typing and its paid full-tag and label receipt in the same checker. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ContextLookupCodes ExplicitProofChecker ExplicitRuleCodes ArithmeticCheckerCoverageBase ArithmeticCheckerCoverage
 ArithmeticEquality ArithmeticAdditionCancellation ArithmeticDigitBounds.
From FiniteSoundness Require DemandStage.
From ManuscriptSourceDecoration Require SourceCut.

From ManuscriptArithmeticDecoration Require OriginalRows RuleStorage Storage SubjectTags TagPackets.
From ManuscriptArithmeticEquations Require AgreementNames.
From ManuscriptObservationCost Require Payment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation qt := ExplicitProofChecker.quote_typing.
Section Typed.
Context {n} {D : Ctx nat n} {s T} (p : SourceCut.E.typ D s T).
Local Abbreviation claim := (ExplicitRuleCodes.encode_judgment
 (ExplicitRuleCodes.TypingJudgment D s T)).
Local Abbreviation xs := [encode(qt p);encode claim].
Definition computation : ArithmeticCheckerCoverageBase.computes Tree xs.
Proof.
 destruct (ExplicitProofChecker.typing_quotation_checked _ _ _ _ p) as [same accepted].
 rewrite <-same; eapply ArithmeticCheckerCoverage.tree_coverage; exact accepted.
Qed.
Definition trace := DemandStage.receipt Tree xs computation.
Definition price := numeral (proj1_sig trace).
Definition tree W R := fact R (Succ W) Tree [literal (qt p);
 tj (nc n) (literal (ContextLookupCodes.encode_ctx D)) (literal (encode_term s)) (literal (encode_term T))].
Definition ready W H := TagPackets.ready_formula W H (literal (qt p))
 (literal (OriginalRows.wire p)) (literal (OriginalRows.labels_of p)).
Theorem install J W R H (raw : derives J (model W R (Succ W)))
 (room : derives J (Le price W)) (tags : derives J (SubjectTags.model (Storage.ceiling W) H)) :
 derives J (And (tree W R) (ready W H)).
Proof.
 pose (replay := DemandStage.replay J Tree xs (proj1_sig trace) W R (proj2_sig trace) room raw).
 pose (row := two_equal J R (Succ W) Tree _ _ _ _
   (ArithmeticEquality.symmetry _ _ _ (AgreementNames.named_literal J (qt p)))
   (ArithmeticEquality.symmetry _ _ _ (AgreementNames.named_literal J claim)) replay).
 destruct (OriginalRows.quoted _ _ _ _ p J W H tags (Payment.within _ _ _ _ _ 0 row))
   as [written full marks].
 exact (and_intro _ _ _ row (and_intro _ _ _ written (and_intro _ _ _ full marks))).
Qed.
End Typed.
Print Assumptions install.
