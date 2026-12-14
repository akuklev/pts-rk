(** Replay both literal scopes at the entry to the arithmetic degree pass.
    The one width allowance covers both trees and every scope below a binder.
    Its argument is bounded by the supplied binary source proof length. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes ExplicitRuleCodes ExplicitProofChecker
 ExplicitCompressedCompiler ExplicitBinaryProofs ProofBinaryCodec ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticBoundedDigits ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions.
From ManuscriptWeakHead Require Import ActiveLabels PassMachine.
From ManuscriptSourceDecoration Require Import SourceCut Coherence SourcePass.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage RuleStorage OriginalRows.
From ManuscriptArithmeticPass Require Import RawViews PassInduction TotalPass.
From ManuscriptArithmeticEquations Require Import AgreementScope AgreementBounds AgreementNames.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ContextLookupCodes.ContextLookupCodes.

Lemma context_size n (G:Ctx nat n) : n<=code_size (encode_ctx G).
Proof. induction G;cbn [encode_ctx empty_code extend_code code_size];lia. Qed.

Theorem input_sizes n (G:Ctx nat n) s T (p:E.typ G s T) :
 let k:=code_size (ExplicitProofChecker.quote_typing p) in
 n+code_size (OriginalRows.wire p)<=k /\ n+code_size (OriginalRows.labels_of p)<=k.
Proof.
 induction p;cbv zeta in *;unfold OriginalRows.wire,OriginalRows.labels_of in *;
 pose proof (context_size _ G);
 cbn [ExplicitProofChecker.quote_typing ExplicitProofChecker.node
  ExplicitRuleCodes.encode_instance ExplicitRuleCodes.encode_list ExplicitRuleCodes.fields
  Coherence.tag marked_source full tags labels encode_term code_size] in *;change (code_size (encode_nat 0)) with 1 in *;split;lia.
Qed.

Section Pass.
Variables (J:list formula) (q:PassInduction.settings) (i a y:term).
Context (background:derives J (TotalPass.background q))
 (A:derives J (Le a (PassInduction.ceiling q))) (Y:derives J (Le y (PassInduction.ceiling q)))
 (last_stage:derives J (Le i (height q)))
 (entry:derives J (ArithmeticBoundedDigits.digitF (ledger q) (bits q) i a))
 (local_model:derives J (old a y)).
Theorem quoted_pass n (G:Ctx nat n) s T (p:E.typ G s T) k
 (budget:code_size (ExplicitProofChecker.quote_typing p)<=k)
 (width:derives J (Le (scope_width k) (seed q)))
 (stage:derives J (Le (Succ (numeral (tree_cap k))) i)) :
 derives J (PassInduction.output q a y (numeral n) (literal (OriginalRows.wire p)) (literal (OriginalRows.labels_of p))).
Proof.
 pose (M:=and_left _ _ _
   (and_right _ _ _ (and_right _ _ _ background))).
 destruct (input_sizes _ _ _ _ p) as [Sx L].
 assert (fits_stage:derives J (Le (Succ (literal (OriginalRows.wire p))) i)).
 { eapply ArithmeticOrderDeductions.transitive;[|exact stage].
   apply ArithmeticSuccessorDeductions.successor_monotone,fit_order,fit_literal;lia. }
 apply (TotalPass.pass_exists J q i a y (numeral n) (literal (OriginalRows.wire p)) (literal (OriginalRows.labels_of p)) background A Y).
 unfold OriginalRows.wire in Sx;unfold OriginalRows.labels_of in L.
 repeat first [exact last_stage|exact fits_stage|exact entry|exact local_model|
 exact (scope_row J k _ _ M width n (full (tag p)) ltac:(lia))|
 exact (scope_row J k _ _ M width n (labels (marked_source p)) ltac:(lia))|apply and_intro].
Defined.

Section BinaryInput.
Variables (b:nat) (c:code) (n:nat) (G:Ctx nat n) (s T:Term nat n).
Context (parsed:ProofBinaryCodec.decode b=Some c) (checked:ExplicitBinaryProofs.proof_check b=true)
 (claim:ExplicitProofChecker.claim c=ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment G s T)).
Local Definition accepted : ExplicitProofChecker.check c=true.
Proof. unfold ExplicitBinaryProofs.proof_check in checked;rewrite parsed in checked;exact checked. Qed.
Let p:=ExplicitCompressedCompiler.accepted_derivation c accepted n G s T claim.
Theorem binary_pass
 (width:derives J (Le (scope_width (ProofBinaryCodec.bitlength b)) (seed q)))
 (stage:derives J (Le (Succ (numeral (tree_cap (ProofBinaryCodec.bitlength b)))) i)) :
 derives J (PassInduction.output q a y (numeral n) (literal (OriginalRows.wire p)) (literal (OriginalRows.labels_of p))).
Proof.
 eapply quoted_pass;[|exact width|exact stage].
 unfold p;rewrite ExplicitCompressedCompiler.accepted_quote.
 pose proof (ProofBinaryCodec.decoded_size b c parsed);lia.
Defined.
(** The actual tagger and the pass use the same two literal outputs. *)
Theorem decorated_binary_pass Z
 (tagger:derives J (SubjectTags.model (Storage.ceiling (numeral (tree_cap (ProofBinaryCodec.bitlength b)))) Z))
 (width:derives J (Le (scope_width (ProofBinaryCodec.bitlength b)) (seed q)))
 (stage:derives J (Le (Succ (numeral (tree_cap (ProofBinaryCodec.bitlength b)))) i)) :
 (RuleStorage.ready J (numeral (tree_cap (ProofBinaryCodec.bitlength b))) Z (literal c)
      (literal (OriginalRows.wire p)) (literal (OriginalRows.labels_of p)) *
 derives J (PassInduction.output q a y (numeral n) (literal (OriginalRows.wire p)) (literal (OriginalRows.labels_of p))))%type.
Proof.
 split;[|exact (binary_pass width stage)].
 assert (small:code_size c<=ProofBinaryCodec.bitlength b).
 { pose proof (ProofBinaryCodec.decoded_size b c parsed);lia. }
 pose proof (fit_order _ _ _ (fit_literal J _ c small)) as storage.
 pose proof (ExplicitCompressedCompiler.accepted_quote c accepted n G s T claim) as rc.
 change (ExplicitProofChecker.quote_typing p=c) in rc.
 rewrite <-rc in storage |- * at 1;exact (OriginalRows.quoted _ _ _ _ p J _ Z tagger storage).
Defined.
End BinaryInput.
End Pass.
Print Assumptions input_sizes.
Print Assumptions binary_pass.
Print Assumptions decorated_binary_pass.
