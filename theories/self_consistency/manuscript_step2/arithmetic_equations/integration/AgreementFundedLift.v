(** Retain every conversion in the actual source elaboration. Both finite
    tables and their widths are explicit. Scope and substitution rows are
    constructed in the original table, including at dependent binders. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticRawSubstitutionModelSyntax ExplicitSourceSize ExplicitSourceRanks.
From ManuscriptSourceDecoration Require Import SourceCut Elaboration.
From ManuscriptElaborationCost Require Import Weight ElaborationPrice.
From ManuscriptArithmeticTyping Require Import TypingProgram AgreementConversion.
From ManuscriptArithmeticEquations Require Import Agreement AgreementScope AgreementLiteralValues.
From AgreementIntegration Require Import AgreementLift.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ExplicitSourceSize.ExplicitSourceSize ExplicitSourceRanks.ExplicitSourceRanks.
Theorem write_original_funded J V W R H n G s T (p:@E.typ n G s T) D telescope g (F:E.typ G T (𝓤 g)) :
 let K:=n+source_height p in
 let B:=typing_size p*ElaborationPrice.row_limit (typing_literals p) (typing_size p) (source_height p) in
 derives J (Le (limit K B) V) -> derives J (TypingProgram.model V R (Succ W) H) ->
 derives J (ArithmeticCheckerFacts.model W R (Succ W)) ->
 derives J (Le (ArithmeticRawSubstitutionModelSyntax.target (scope_width (ambient K B+B))) W) ->
 conversions J V H (lift_typing n G s T p D telescope g F).
Proof.
 intros K B room six original service.
 exact (write_original J V R (Succ W) H _ _ _ _ p D telescope g F room six
  (original_rows_from_model J W R (ambient K B) B original service)).
Defined.
Print Assumptions write_original_funded.
