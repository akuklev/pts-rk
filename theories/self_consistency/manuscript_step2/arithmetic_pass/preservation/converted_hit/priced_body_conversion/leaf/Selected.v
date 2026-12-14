(** Execute the priced leaf deletion at the inner key of the conversion.
    Its full and label outputs are the literal flag-one link outputs. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptPricedDeletion Require Allocated Ledger Rows Leaves.
From ManuscriptBodyConversionLeaf Require Peel.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedReturn Require Shell.
From ManuscriptPricedBodyConversion Require Same.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation Q := Double.ceiling.
Local Abbreviation le G x y := (derives G(Le x y)).

Definition hit PW PH degree annotation (a:env) :=
 DegreeProgram.link PW PH degree(TypingProgram.lam(a 3)(a 6))(TypingProgram.lam annotation(a 7))
 (a 11)(a 12)(a 13)(a 14)(Succ Zero).

Definition use G a A d h Z := forall J f,TypingViews.moves G J f->forall p T c,
 Models.receiver J p->derives J(Same.cut(p 12)(p 13)(rn f(a 11))(rn f A)T)->
 derives J(CertificateLabels.paired(p 16)(p 17)(p 14)(p 15)(rn f(a 0))(rn f(a 1))(rn f(a 2))
   c(rn f(a 13))(rn f(a 14))T(rn f(a 9)))->
 le J c(Q(Ledger.height(rn f d)(rn f h)))->derives J(rename_formula f Z).

Theorem from_link G W R V H L K CW CR PW PH degree annotation kind a A k ep tail d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (pass:derives G(DegreeProgram.table PW CW CR PH))(link:derives G(hit PW PH degree annotation a))
 (physical:derives G(Peel.shape a A k ep))(leaf:derives G(Eq k(unary(Leaves.tag kind)tail)))
 (paid:Ledger.inputs G a d h)(go:use G a A d h Z):derives G Z.
Proof.
 pose(parent:=Peel.physical _ _ _ _ _ _ _ _ _ physical body).
 pose(inner:=Peel.child _ _ _ _ _ _ _ _ _ _ _ source parent).
 eapply(Allocated.from_link G W R V H L K CW CR PW PH degree annotation kind(Peel.inner a k A)tail d h Z
  source inner operand raw pass link leaf(Peel.sizes _ _ _ _ _ _ _ physical paid)).
 intros J f mv p T S c packet;destruct packet as [receiver pair cut table trace bill full marks family].
 exact(go J f mv p T c receiver cut pair bill).
Qed.
Print Assumptions from_link.
