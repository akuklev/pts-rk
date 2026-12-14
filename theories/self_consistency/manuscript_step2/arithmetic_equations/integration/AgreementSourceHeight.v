(** Bound the funded binary entry point by the original elaboration height. *)
From Stdlib Require Import Lia.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ExplicitRuleCodes ExplicitProofChecker ExplicitBinaryProofs
 ExplicitCompressedCompiler ProofBinaryCodec ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticTreeCodes ArithmeticOrderDeductions ArithmeticNumeralDeductions.
From ManuscriptWeakHead Require Import ActiveLabels.
From ManuscriptSourceDecoration Require Import SourceCut SourcePass.
From ManuscriptElaborationCost Require Import ElaborationPrice.
From ManuscriptArithmeticDecoration Require Import OriginalRows SubjectTags Storage RuleStorage.
From ManuscriptArithmeticPass Require Import PassInduction TowerFunding TowerExecution.
From ManuscriptArithmeticEquations Require Import AgreementScope AgreementBounds.
From AgreementIntegration Require Import AgreementSourcePass AgreementTowerEntry AgreementPassHeight AgreementHeightEntry.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Lemma stages_source n (G:Ctx nat n) s T (p:E.typ G s T):stages (marked_source p)<=source_height p.
Proof. induction p;cbn [marked_source stages source_height];lia. Qed.
Theorem height_funded J q z start H b c n (G:Ctx nat n) s T
 (parsed:ProofBinaryCodec.decode b=Some c)(valid:ExplicitBinaryProofs.proof_check b=true)
 (claim:ExplicitProofChecker.claim c=ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment G s T)) :
 let p:=ExplicitCompressedCompiler.accepted_derivation c (AgreementSourcePass.accepted b c parsed valid) n G s T claim in
 let B:=ProofBinaryCodec.bitlength b in let Q:=numeral(tree_cap B) in
 derives J(pass_models q)->derives J(room q z start)->derives J(SubjectTags.model (Storage.ceiling Q) H)->
 derives J(Le(scope_width B)(seed q))->derives J(Le(numeral(source_height p))(height q))->
 (RuleStorage.ready J Q H (literal c) (literal (OriginalRows.wire p))(literal(OriginalRows.labels_of p)) *
 derives J(TowerExecution.result q (numeral n)(literal(OriginalRows.wire p))(literal(OriginalRows.labels_of p))))%type.
Proof.
 intros p B Q models tower tagger space depth.
 apply (from_original J q z start H b c n G s T parsed valid claim models tower tagger space).
 eapply ArithmeticOrderDeductions.transitive;[|exact depth];apply ArithmeticNumeralDeductions.order,stages_source.
Defined.
Print Assumptions height_funded.
