(** Same physical inputs and outputs in the pass, six-rule and label tables.
    Every certificate below is the quotation of an explicit closed derivation. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport.
From ManuscriptWeakHead Require Import ScopedEvaluation.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram SixCode.
From ManuscriptPassLabels Require CertificateLabels Quotation.
From ManuscriptHigherApplication Require ExampleTerms PhysicalPass Certificates.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation source:= (ExampleTerms.source_proof empty).
Local Abbreviation operator:= (ExampleTerms.operator_proof empty).
Local Abbreviation uncovered:= (ExampleTerms.exposed_proof empty).
Local Abbreviation argument:= (ExampleTerms.argument_proof empty).
Local Abbreviation residual:= (ExampleTerms.residual_proof empty).
Definition paired {s T g} V H L K(j:@judgment 0 empty s T g):=
 CertificateLabels.paired L K V H Zero(SixCode.type_context empty)(SixCode.grade_context empty)(SixCode.certificate j)
 (SixCode.wire s)(Quotation.labelled j)(SixCode.wire T)(numeral g).
Definition budget:=Quotation.sum [Quotation.cost source;Quotation.cost operator;Quotation.cost argument;Quotation.cost residual;Quotation.cost uncovered].
Definition result P F V H L K:=And(paired V H L K source)(And(paired V H L K operator)(And(paired V H L K uncovered)(And(paired V H L K argument)
 (And(paired V H L K residual)(And
 (DegreeProgram.pass P F(numeral 3)(SixCode.wire(@ExampleTerms.operator 0))(Quotation.labelled operator)
  PhysicalPass.ex PhysicalPass.eh(numeral 1))
 (And(DegreeProgram.link P F(numeral 3)PhysicalPass.ex PhysicalPass.eh PhysicalPass.aw PhysicalPass.ah
   PhysicalPass.output PhysicalPass.output_marks(numeral 1))
 (DegreeProgram.pass P F(numeral 3)(SixCode.wire(@ExampleTerms.source 0))(Quotation.labelled source)
  (SixCode.wire(@ExampleTerms.residual 0))(Quotation.labelled residual)(numeral 2)))))))).
Theorem checked G W R P F V H L K
 (pass_model:derives G(DegreeProgram.table P W R F))(six:derives G(TypingProgram.model V R(Succ W)H))
 (marks:derives G(CertificateLabels.model L K))
 (pass_room:derives G(Le(PhysicalPass.budget PhysicalPass.stages)P))
 (six_room:derives G(Le Certificates.budget V))(label_room:derives G(Le budget L))
 (pass_calls:PhysicalPass.supported G W R PhysicalPass.stages)(typing_calls:Certificates.raw_calls G W R)
 (domains:Certificates.codes G V H):derives G(result P F V H L K).
Proof.
 pose(rows:=Certificates.all G W R V H six typing_calls domains six_room).
 pose(walk:=PhysicalPass.replay G W R P F pass_model pass_room pass_calls).
 Local Ltac literal_pair rows marks label_room j i:=
   apply and_intro;[apply(rows(Certificates.head(Certificates.register j)));
    cbn [map In Certificates.stages Certificates.trace Certificates.contexts Certificates.newest List.app
     ExampleTerms.source_proof ExampleTerms.operator_proof ExampleTerms.exposed_proof ExampleTerms.body_proof
     ExampleTerms.value_proof ExampleTerms.argument_proof ExampleTerms.residual_proof];
    repeat first[left;reflexivity|right];reflexivity|
    apply(Quotation.realize _ _ _ _ _ _ _ _ j marks);
    exact(ArithmeticOrderDeductions.ArithmeticOrderDeductions.transitive _ _ _ _
     (Quotation.inside _ [Quotation.cost source;Quotation.cost operator;Quotation.cost argument;Quotation.cost residual;Quotation.cost uncovered]i)label_room)].
 apply and_intro;[literal_pair rows marks label_room constr:(source) 0|].
 apply and_intro;[literal_pair rows marks label_room constr:(operator) 1|].
 apply and_intro;[literal_pair rows marks label_room constr:(uncovered) 4|].
 apply and_intro;[literal_pair rows marks label_room constr:(argument) 2|apply and_intro].
 - literal_pair rows marks label_room constr:(residual) 3.
 - pose(pair0:=and_right _ _ _ walk). apply and_intro.
   + eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ walk)].
     assert(b:derives G(Eq PhysicalPass.bcount Zero))by(eapply ArithmeticEquality.ArithmeticEquality.transitivity;
      [apply ArithmeticEquality.ArithmeticEquality.addition_right,arithmetic,addition_zero|apply arithmetic,addition_zero]).
     assert(i:derives G(Eq PhysicalPass.icount(numeral 1)))by(eapply ArithmeticEquality.ArithmeticEquality.transitivity;
       [apply ArithmeticEquality.ArithmeticEquality.addition_right,ArithmeticEquality.ArithmeticEquality.addition_right,b|
       eapply ArithmeticEquality.ArithmeticEquality.transitivity;[apply ArithmeticEquality.ArithmeticEquality.addition_right,arithmetic,addition_zero|apply arithmetic,addition_zero]]).
     repeat split;first[exact i|apply eq_reflexivity|exact tt].
   + apply and_intro;[exact(and_left _ _ _ pair0)|]. eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ pair0)].
     repeat split;first[apply PhysicalPass.exact_count|apply eq_reflexivity|exact tt].
Qed.
Print Assumptions checked.
