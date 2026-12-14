(** The original grade-three application fires after its operator becomes a
    lambda. The original source, both hits, and the residual are replayed
    before adding a conversion to the residual's certificate. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds CertificateSerialization ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram SixCode TypingRows.
From ManuscriptPassLabels Require CertificateLabels Quotation.
From ManuscriptHigherApplication Require ExampleTerms HigherApplication PhysicalPass DomainCodes RawServices Realized BudgetShift.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptPassCertificateCost Require Rewrite Composition.
From ManuscriptHitPrice Require TraceAllowance.
From ManuscriptRoundPropagation Require Room.
From ManuscriptPaddedHit Require Padding.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation source := (ExampleTerms.source_proof empty).
Local Abbreviation residual := (ExampleTerms.residual_proof empty).
Definition old:=SixCode.certificate source.
Definition clean:=SixCode.certificate residual.
Definition T:=SixCode.wire(@ExampleTerms.first 0).
Definition t:=SixCode.erased(@ExampleTerms.first 0).
Definition s:=SixCode.wire(@ExampleTerms.residual 0).
Definition h:=Quotation.labelled residual.
Definition op:=SixCode.certificate(ExampleTerms.argument_proof empty).
Definition body:=SixCode.certificate(ExampleTerms.body_proof empty).
Definition scope_size:=code_size(encode_term(erase(@ExampleTerms.first 0))).
Definition raw_width:=Add Realized.raw_budget(AgreementScope.scope_width scope_size).
Definition old_depth B:=Padding.depth(numeral B)old.
Definition q B:=Padding.key(old_depth B)T clean t.
Definition bills B:=[Realized.six_budget;HigherApplication.budget;PhysicalPass.budget PhysicalPass.stages;
 Padding.price(old_depth B)Zero t;CertificateJoin.type_address Zero(SixCode.type_context empty)(SixCode.grade_context empty)(q B)s T(numeral 1);
 CertificateJoin.label_address(q B)h;op;body;q B].
Definition middle B:=Quotation.sum(bills B).
Definition V B:=Room.six(middle B).
Definition result B F H K M:=And(HigherApplication.result(V B)F(V B)H(V B)K)
 (And(CertificateLabels.paired(V B)K(V B)H Zero(SixCode.type_context empty)(SixCode.grade_context empty)(q B)s h T(numeral 1))
 (And(Rewrite.row(V B)M(TraceAllowance.payload(middle B))op body(q B))(Not(Composition.ticket(numeral B)old(q B))))).
Lemma classifier G W R V0 H (raw:derives G(model W R(Succ W)))(joint:derives G(TypingProgram.model V0 R(Succ W)H))
 (donor:le G(RawServices.cost DomainCodes.donors)W)(fund:le G DomainCodes.budget V0):
 derives G(fact H(Succ V0)Code[Zero;T;t]).
Proof.
 apply(DomainCodes.replay G W R V0 H joint raw donor DomainCodes.stages [] (fun _ x=>x)
  DomainCodes.order fund ltac:(intros z bad;contradiction) (Code,[Zero;T;t])).
 do 4 right;left;reflexivity.
Qed.
Lemma ground t:BudgetShift.closed t->subst_term(fun _=>Zero)t=t.
Proof.
 unfold BudgetShift.closed,shift_term;induction t;simpl;intro H.
 - injection H as h;lia.
 - reflexivity.
 - injection H as h;apply f_equal,IHt,h.
 - injection H as a b;apply f_equal2;[apply IHt1,a|apply IHt2,b].
 - injection H as a b;apply f_equal2;[apply IHt1,a|apply IHt2,b].
 - injection H as h;apply f_equal,IHt,h.
Qed.
Lemma allowance_closed B : subst_term(fun _=>Zero)(TraceAllowance.allowance(numeral B)old)=TraceAllowance.allowance(numeral B)old.
Proof.
 apply ground;unfold TraceAllowance.allowance,Double.ceiling,Composition.weight,Composition.factor.
 do 2 apply (f_equal Exp);apply (f_equal2 Mul).
 - exact(BudgetShift.plus _ _ (BudgetShift.num 8)(BudgetShift.next _ (BudgetShift.num B))).
 - exact(BudgetShift.next old (BudgetShift.certificate _ _ _ _ _ source)).
Qed.
Local Opaque Padding.depth Padding.price ArithmeticTermTowerBounds.iterate.
Theorem checked G B R F H K M
 (raw:derives G(model raw_width R(Succ raw_width)))(pass:derives G(DegreeProgram.table(V B)raw_width R F))
 (six:derives G(TypingProgram.model(V B)R(Succ raw_width)H))(labels:derives G(CertificateLabels.model(V B)K))
 (trace:derives G(Rewrite.table(V B)M)):derives G(result B F H K M).
Proof.
 pose(fee:=fun i=>Quotation.inside G(bills B)i).
 pose(in_six:=fun i=>transitive _ _ _ _ (fee i)(ArithmeticTermTowerBounds.increasing 1536 G(middle B))).
 pose(in_payload:=fun i=>transitive _ _ _ _ (fee i)(ArithmeticTermTowerBounds.increasing 1088 G(middle B))).
 pose(rw:=ArithmeticAdditionCancellation.extend_right G Realized.raw_budget(AgreementScope.scope_width scope_size)).
 pose(run:=Realized.checked G raw_width R (V B)F(V B)H(V B)K raw pass six labels rw (in_six 2)(in_six 0)(in_six 1)).
 apply and_intro;[exact run|].
 pose(pair:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ run))))).
 pose(code:=classifier G raw_width R (V B)H raw six(RawServices.right _ _ _ _ rw)(RawServices.right _ _ _ _(in_six 0))).
 pose(scope:=AgreementScope.scope_row G scope_size raw_width R raw(ArithmeticDigitBounds.extend_left _ _ _)
  0 (erase(@ExampleTerms.first 0)) (PeanoNat.Nat.le_refl _)).
 unfold result in *;unfold q,V,old_depth in *.
 exact(Padding.accepted G(numeral B)old raw_width R(Room.six(middle B))H(Room.six(middle B))K(middle B)M op body Zero
  (SixCode.type_context empty)(SixCode.grade_context empty)clean s h T(numeral 1)t(allowance_closed B)six labels(reflexive _ _)trace
  pair code scope(in_six 3)(in_six 4)(in_six 5)(in_payload 6)(in_payload 7)(in_payload 8)).
Qed.
Print Assumptions checked.
