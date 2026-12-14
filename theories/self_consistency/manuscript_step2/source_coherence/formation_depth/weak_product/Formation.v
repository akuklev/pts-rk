(** Install an original sort formation, its decoded grade and its actual
    tagger receipt. The finite trace price is specific to the quoted proof. *)
From Stdlib Require Import List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ContextLookupCodes ExplicitProofChecker ExplicitRuleCodes ArithmeticCheckerCoverage
 ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptWeakProduct Require Typed.
From ManuscriptSourceDecoration Require SourceCut.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptArithmeticDecoration Require OriginalRows RuleStorage Storage SubjectTags.
From ManuscriptArithmeticEquations Require AgreementScope AgreementNames.
From ManuscriptObservationCost Require Payment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation qt := ExplicitProofChecker.quote_typing.
Section Formation.
Context {n} {D : Ctx nat n} {s g} (p : SourceCut.E.typ D s (𝓤 g)).
Definition price := Add (Typed.price p) (AgreementScope.scope_width (code_size (encode_nat g))).
Definition packet W R H := Faithful.formed W R H (nc n) (literal (ContextLookupCodes.encode_ctx D))
 (literal (encode_term s)) (nc g) (literal (qt p)) (literal (OriginalRows.wire p))
 (literal (OriginalRows.labels_of p)) (numeral g).
Theorem install J W R H (raw : derives J (model W R (Succ W)))
 (room : derives J (Le price W)) (tags : derives J (SubjectTags.model (Storage.ceiling W) H)) :
 derives J (packet W R H).
Proof.
 pose (fund := transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _) room).
 pose (typed := Typed.install p J W R H raw fund tags).
 pose (num := AgreementScope.natural_row J (code_size (encode_nat g)) W R raw
   (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ _ _) room) g (Nat.le_refl _)).
 exact (and_intro _ _ _ (and_left _ _ _ typed) (and_intro _ _ _ num (and_right _ _ _ typed))).
Qed.
End Formation.
Print Assumptions install.
