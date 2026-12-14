(** Reuse the same padded certificate in a larger prescribed receiver. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram SixCode.
From ManuscriptPassLabels Require CertificateLabels Quotation.
From ManuscriptHigherApplication Require ExampleTerms HigherApplication PhysicalPass DomainCodes RawServices Realized.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptPassCertificateCost Require Rewrite Composition.
From ManuscriptHitPrice Require TraceAllowance.
From ManuscriptRoundPropagation Require Room.
From ManuscriptPaddedHit Require Site Padding.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition result B m F H K M:=
 let V:=Room.six m in And(HigherApplication.result V F V H V K)
 (And(CertificateLabels.paired V K V H Zero(SixCode.type_context empty)(SixCode.grade_context empty)(Site.q B)Site.s Site.h Site.T(numeral 1))
 (And(Rewrite.row V M(TraceAllowance.payload m)Site.op Site.body(Site.q B))(Not(Composition.ticket(numeral B)Site.old(Site.q B))))).
Local Opaque Padding.depth Padding.price ArithmeticTermTowerBounds.iterate.
Theorem checked G B m R F H K M (fits:derives G(Le(Site.middle B)m))
 (raw:derives G(model Site.raw_width R(Succ Site.raw_width)))
 (pass:derives G(DegreeProgram.table(Room.six m)Site.raw_width R F))
 (six:derives G(TypingProgram.model(Room.six m)R(Succ Site.raw_width)H))
 (labels:derives G(CertificateLabels.model(Room.six m)K))(trace:derives G(Rewrite.table(Room.six m)M)):
 derives G(result B m F H K M).
Proof.
 pose(fee:=fun i=>transitive _ _ _ _ (Quotation.inside G(Site.bills B)i)fits).
 pose(in_six:=fun i=>transitive _ _ _ _ (fee i)(ArithmeticTermTowerBounds.increasing 1536 G m)).
 pose(in_payload:=fun i=>transitive _ _ _ _ (fee i)(ArithmeticTermTowerBounds.increasing 1088 G m)).
 pose(rw:=ArithmeticAdditionCancellation.extend_right G Realized.raw_budget(AgreementScope.scope_width Site.scope_size)).
 pose(run:=Realized.checked G Site.raw_width R _ F _ H _ K raw pass six labels rw (in_six 2)(in_six 0)(in_six 1)).
 apply and_intro;[exact run|].
 pose(pair:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ run))))).
 pose(code:=Site.classifier G Site.raw_width R _ H raw six(RawServices.right _ _ _ _ rw)(RawServices.right _ _ _ _(in_six 0))).
 pose(scope:=AgreementScope.scope_row G Site.scope_size Site.raw_width R raw(ArithmeticDigitBounds.extend_left _ _ _)
  0 (erase(@ExampleTerms.first 0)) (PeanoNat.Nat.le_refl _)).
 exact(Padding.accepted G(numeral B)Site.old Site.raw_width R _ H _ K m M Site.op Site.body Zero
  (SixCode.type_context empty)(SixCode.grade_context empty)Site.clean Site.s Site.h Site.T(numeral 1)Site.t
  (Site.allowance_closed B)six labels(reflexive _ _)trace pair code scope(in_six 3)(in_six 4)(in_six 5)(in_payload 6)(in_payload 7)(in_payload 8)).
Qed.
Print Assumptions checked.
