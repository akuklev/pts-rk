(** The two tags inserted by the EA rules agree, field for field, with the
    native tagged evaluator on the actual original proof quotation. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ExplicitRuleCodes ExplicitProofChecker ExplicitCompressedCompiler ExplicitBinaryProofs ProofBinaryCodec
 ArithmeticOrderDeductions ArithmeticCheckerProgram.
From ManuscriptWeakHead Require Import PassMachine.
From ManuscriptSourceDecoration Require Import SourceCut Coherence SourcePass.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage RuleStorage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.

Local Abbreviation code_of := ExplicitProofChecker.quote_typing.
Definition wire {n G t T} (p : @E.typ n G t T) := encode_term (full (tag p)).
Definition labels_of {n G t T} (p : @E.typ n G t T) := encode_term (labels (marked_source p)).
Definition registers (r : ExplicitRuleCodes.instance) (params children results : list code) i :=
  nth i (map literal (ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.conclusion r) ::
                     params ++ children ++ results)) Zero.

Definition child_fits G W k a i (ok:i < SubjectTags.kids k)
 (C : derives G (Le (SubjectTags.node k a) W)) :
 derives G (Le (a (S (SubjectTags.fields k)+i)) W).
Proof.
 eapply ArithmeticOrderDeductions.transitive; [apply RuleStorage.child,ok|].
 eapply ArithmeticOrderDeductions.transitive; [apply (root_space 0);lia|exact C].
Defined.

Local Ltac recurse k a i ih M C :=
  apply ih; [exact M|exact (child_fits _ _ k a i ltac:(cbn [SubjectTags.kids];lia) C)].

Theorem quoted n (G : Ctx nat n) t T (p : E.typ G t T) : forall J W H,
 derives J (SubjectTags.model (ceiling W) H) -> derives J (Le (literal (code_of p)) W) ->
 ready J W H (literal (code_of p)) (literal (wire p)) (literal (labels_of p)).
Proof.
 induction p; intros J W H M C.
 - pose (a:=registers (ExplicitRuleCodes.RSort G i) (ExplicitRuleCodes.fields _ G [encode_nat i])
   [ExplicitProofChecker.quote_context w] []).
   exact (seal J W H sort_case a M C tt).
 - pose (a:=registers (ExplicitRuleCodes.RVariable G i) (ExplicitRuleCodes.fields _ G [encode_nat (fin_number i)])
   [ExplicitProofChecker.quote_context w] []).
   exact (seal J W H variable_case a M C tt).
 - pose (v:=registers (ExplicitRuleCodes.RProduct G A B a b)
     (ExplicitRuleCodes.fields _ G [encode_term A;encode_term B;encode_nat a;encode_nat b])
     [code_of p1;code_of p2] [wire p1;labels_of p1;wire p2;labels_of p2]).
   apply (seal J W H product_case v M C); split;
     [recurse product_case v 0 IHp1 M C|recurse product_case v 1 IHp2 M C].
 - pose (v:=registers (ExplicitRuleCodes.RLambda G A B t a b)
     (ExplicitRuleCodes.fields _ G [encode_term A;encode_term B;encode_term t;encode_nat a;encode_nat b])
     [code_of p1;code_of p2;code_of p3] [wire p1;labels_of p1;wire p3;labels_of p3]).
   apply (seal J W H lambda_case v M C); split;
     [recurse lambda_case v 0 IHp1 M C|recurse lambda_case v 2 IHp3 M C].
 - pose (v:=registers (ExplicitRuleCodes.RApplication G A B f u)
     (ExplicitRuleCodes.fields _ G [encode_term A;encode_term B;encode_term f;encode_term u])
     [code_of p1;code_of p2] [wire p1;labels_of p1;wire p2;labels_of p2]).
   apply (seal J W H application_case v M C); split;
     [recurse application_case v 0 IHp1 M C|recurse application_case v 1 IHp2 M C].
 - pose (v:=registers (ExplicitRuleCodes.RConversion G t A B a)
     (ExplicitRuleCodes.fields _ G [encode_term t;encode_term A;encode_term B;encode_nat a])
     [code_of p;ExplicitProofChecker.quote_equality e] [wire p;labels_of p]).
   apply (seal J W H conversion_case v M C); recurse conversion_case v 0 IHp M C.
Defined.

Section Input.
Variable p : nat.
Variable c : code.
Variable decoded : ProofBinaryCodec.decode p = Some c.
Variable accepted : ExplicitBinaryProofs.proof_check p = true.
Variable n : nat.
Variable G : Ctx nat n.
Variables t T : Term nat n.
Variable claim : ExplicitProofChecker.claim c = ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment G t T).
Local Definition checked : ExplicitProofChecker.check c=true.
Proof. unfold ExplicitBinaryProofs.proof_check in accepted; rewrite decoded in accepted;exact accepted. Qed.
Local Abbreviation original := (ExplicitCompressedCompiler.accepted_derivation c checked n G t T claim).
Theorem from_binary J W H (M : derives J (SubjectTags.model (ceiling W) H))
 (C : derives J (Le (literal c) W)) : ready J W H (literal c) (literal (wire original)) (literal (labels_of original)).
Proof.
  pose proof (ExplicitCompressedCompiler.accepted_quote c checked n G t T claim) as E.
  rewrite <- E in C |- * at 1; exact (quoted _ _ _ _ original J W H M C).
Defined.
End Input.

Print Assumptions quoted.
Print Assumptions from_binary.
