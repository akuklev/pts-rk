(** Feed the quoted source pair to the tower-funded arithmetic pass. All
    required sizes are computed from the accepted binary source and scope
    rows and intermediate workspace models are constructed in EA. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker ExplicitBinaryProofs
 ExplicitCompressedCompiler ProofBinaryCodec ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticSuccessorDeductions.
From ManuscriptWeakHead Require Import PassMachine.
From ManuscriptSourceDecoration Require Import SourceCut Coherence SourcePass.
From ManuscriptArithmeticDecoration Require Import OriginalRows SubjectTags Storage RuleStorage.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews PassInduction TowerSampling TowerFunding TowerExecution.
From ManuscriptArithmeticEquations Require Import AgreementScope AgreementBounds AgreementNames.
From AgreementIntegration Require Import AgreementSourcePass.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition pass_models p:=And (table (width p) (service p) (raw p) (history p))
 (And (old (service p) (raw p)) (And (old (seed p) (source p))
 (And (Le (degree p) (seed p)) (And (Le (seed p) (PassInduction.ceiling p)) (Le (height p) (PassInduction.ceiling p)))))).
Local Ltac component i h:=lazymatch i with 0=>exact(and_left _ _ _ h)|S ?j=>let r:=constr:(and_right _ _ _ h) in component j r end.
Local Ltac tail_at i h:=lazymatch i with 0=>exact h|S ?j=>let r:=constr:(and_right _ _ _ h) in tail_at j r end.
Theorem tower_from_binary J q z start H b c n (G:Ctx nat n) s T
 (parsed:ProofBinaryCodec.decode b=Some c) (valid:ExplicitBinaryProofs.proof_check b=true)
 (claim:ExplicitProofChecker.claim c=ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment G s T))
 (M:derives J (pass_models q)) (tower:derives J (TowerFunding.room q z start)) :
 let p:=ExplicitCompressedCompiler.accepted_derivation c (AgreementSourcePass.accepted b c parsed valid) n G s T claim in
 let B:=ProofBinaryCodec.bitlength b in let bound:=numeral (tree_cap B) in
 derives J (SubjectTags.model (Storage.ceiling bound) H) ->
 derives J (Le (scope_width B) (seed q)) -> derives J (Le (Succ bound) (height q)) ->
 (RuleStorage.ready J bound H (literal c) (literal (OriginalRows.wire p)) (literal (OriginalRows.labels_of p)) *
  derives J (TowerExecution.result q (numeral n) (literal (OriginalRows.wire p)) (literal (OriginalRows.labels_of p))))%type.
Proof.
 intros p B bound tagger room last.
 pose proof (ExplicitCompressedCompiler.accepted_quote c (AgreementSourcePass.accepted b c parsed valid) n G s T claim) as roundtrip.
 change (ExplicitProofChecker.quote_typing p=c) in roundtrip.
 assert (size:code_size c<=B) by (unfold B;pose proof (ProofBinaryCodec.decoded_size b c parsed);lia).
 split.
 - pose proof (fit_order _ _ _ (fit_literal J _ c size)) as storage.
   rewrite <-roundtrip in storage |- * at 1;exact (OriginalRows.quoted _ _ _ _ p J _ H tagger storage).
 - destruct (input_sizes _ _ _ _ p) as [Sx L];rewrite roundtrip in Sx,L.
   assert (source_model:derives J (old (seed q) (source q))) by (component 2 M).
   apply (TowerExecution.run _ _ _ _ _ _ _ tower);unfold TowerExecution.inputs.
   apply and_intro;[component 0 M|apply and_intro;[component 1 M|apply and_intro;[component 2 M|
   apply and_intro;[component 3 M|apply and_intro;[component 4 M|apply and_intro;[tail_at 5 M|]]]]]].
   apply and_intro;[|apply and_intro].
   + eapply ArithmeticOrderDeductions.transitive;[|exact last].
     apply ArithmeticSuccessorDeductions.successor_monotone,fit_order,fit_literal;lia.
   + unfold OriginalRows.wire in Sx;exact (scope_row J B _ _ source_model room n (full (tag p)) ltac:(lia)).
   + unfold OriginalRows.labels_of in L;exact (scope_row J B _ _ source_model room n (labels (marked_source p)) ltac:(lia)).
Defined.
Print Assumptions tower_from_binary.
