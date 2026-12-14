(** The operand induction relates the processed subject back to its input.
    Both physical certificates retain the same full classifier and grade.
    The subject and its marker have independent wires. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require ErasureFunctionViews.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result.
From ManuscriptHitFamilies Require Rows.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
(** Source rows use label and typing tables 0/1 and 2/3. The processed pair
    uses 4/5 and 6/7. Registers 8/9 hold the joint erasure/equality model. *)
Definition holds (p:env) n D E c s h q t l A g:=
 And(CertificateLabels.paired(p 0)(p 1)(p 2)(p 3)n D E c s h A g)
 (And(CertificateLabels.paired(p 4)(p 5)(p 6)(p 7)n D E q t l A g)
 (Rows.result(p 8)(p 8)(p 9)n t s)).
Lemma holds_ren p n D E c s h q t l A g f:rename_formula f(holds p n D E c s h q t l A g)=
 holds(act f p)(rn f n)(rn f D)(rn f E)(rn f c)(rn f s)(rn f h)(rn f q)(rn f t)(rn f l)(rn f A)(rn f g).
Proof. unfold holds;cbn [rename_formula];rewrite !Result.pair_ren,Rows.result_ren;reflexivity. Qed.
Lemma bounded_step p n D E c s h q t l A g:bounded(holds p n D E c s h q t l A g).
Proof. unfold holds,CertificateLabels.paired;repeat first[apply fact_bounded|apply Rows.small|apply bounded_and]. Qed.
Lemma put G p n D E c s h q t l A g after before d
 (old:derives G(CertificateLabels.paired(p 0)(p 1)(p 2)(p 3)n D E c s h A g))
 (new:derives G(CertificateLabels.paired(p 4)(p 5)(p 6)(p 7)n D E q t l A g))
 (left:derives G(ErasureFunctionViews.erases(p 8)(p 9)n t after))
 (right:derives G(ErasureFunctionViews.erases(p 8)(p 9)n s before))
 (signed:derives G(SignedRows.row(p 8)(p 9)n d after before)):
 derives G(holds p n D E c s h q t l A g).
Proof.
 apply and_intro;[exact old|];apply and_intro;[exact new|].
 eapply Rows.put;[exact(Workspace.field _ _ _ _ _ 2 left)|exact(Workspace.field _ _ _ _ _ 2 right)|
 exact(Workspace.field _ _ _ _ _ 1 signed)|exact left|exact right|exact signed].
Qed.
Print Assumptions put.
