(** Read the body certificate and numeric fields in the child tables.
    Each input register has a bound from one of these physical rows. *)
From Stdlib Require Import List.
From ManuscriptSourceTyping Require Import FormationSites LambdaDegree.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage Storage.
From ManuscriptObservationCost Require Payment.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeSeed Require SeedRows.
From AgreementIntegration Require AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticHornInstanceSyntax ArithmeticHornProofs ArithmeticClauseInvariant
 ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticModelCarrier ArithmeticBinaryConstructors ArithmeticTermTowerBounds
 ArithmeticCallBounds ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R q xs:=(fact R(Succ W)q xs).
Local Ltac open_clause :=
 unfold FormationSites.premises in *;
 cbn [rule_lambda ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values] in *;
 cbv beta iota zeta delta [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map] in *;
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in *.
Local Ltac get H:=first[exact(and_left _ _ _ H)|let next:=constr:(and_right _ _ _ H)in get next].
Lemma numbers G Q R z (F:derives G(FormationSites.premises Q R rule_lambda z)):
 derives G(And(row Q R Natural[z 0;z 2])(And(row Q R Natural[z 7;z 9])(row Q R Natural[z 8;z 10]))).
Proof. open_clause;repeat first[get F|apply and_intro]. Qed.
Lemma move_clause G Q R W P z (old:derives G(model Q R(Succ Q)))(new:derives G(model W P(Succ W)))
 (inc:derives G(Le Q W))(F:derives G(FormationSites.premises Q R rule_lambda z)):
 derives G(FormationSites.premises W P rule_lambda z).
Proof. open_clause;repeat first[solve[eapply ArithmeticModelCarrier.original_fact;[exact inc|exact old|exact new|get F]]|
 apply eq_reflexivity|apply and_intro]. Qed.

Theorem from_body G z pd pf pb A ha t ht B proof base Q R tags S J Y N W P V H L K D E
 (tagger:derives G(SubjectTags.model(Storage.ceiling Q)tags))
 (top:derives G(Le(SubjectTags.node SubjectTags.lambda_case(lambda_source z pd pf pb A ha t ht))Q))
 (children:RuleStorage.previous G Q tags SubjectTags.lambda_case(lambda_source z pd pf pb A ha t ht))
 (raw:derives G(model Q R(Succ Q)))(receiving:derives G(model W P(Succ W)))(inc:derives G(Le Q W))
 (six0:derives G(TypingProgram.model S R(Succ Q)J))(six:derives G(TypingProgram.model V P(Succ W)H))
 (labels0:derives G(CertificateLabels.model Y N))(labels:derives G(CertificateLabels.model L K))
 (qfit:derives G(Le Q base))(sfit:derives G(Le S base))(yfit:derives G(Le Y base))
 (rfit:derives G(Le(Workspace.price(Succ base))W))
 (vfit:derives G(Le(PhysicalWrites.width(Succ base))V))(lfit:derives G(Le(PhysicalWrites.width(Succ base))L))
 (facts:derives G(FormationSites.premises Q R rule_lambda z))
 (body:derives G(CertificateLabels.paired Y N S J(Succ(z 2))(TypingProgram.extend D A)(TypingProgram.extend E(z 9))proof t ht B(z 10))):
 derives G(Or(conclusion Q tags z pd pf pb A ha t ht B proof V H L K D E(z 10))
             (conclusion Q tags z pd pf pb A ha t ht B proof V H L K D E(Succ(z 9)))).
Proof.
 pose(ns:=numbers _ _ _ _ facts). pose(n:=and_left _ _ _ ns).
 pose(a:=and_left _ _ _(and_right _ _ _ ns)). pose(b:=and_right _ _ _(and_right _ _ _ ns)).
 pose(ty:=and_left _ _ _ body). pose(label:=and_right _ _ _ body).
 pose(w:=ArithmeticTermTowerBounds.increasing 256 G(Succ base)).
 pose(sv:=transitive _ _ _ _(successor_right _ _ _ sfit)(transitive _ _ _ _ w vfit)).
 pose(yl:=transitive _ _ _ _(successor_right _ _ _ yfit)(transitive _ _ _ _ w lfit)).
 pose(dom:=transitive _ _ _ _(Payment.within _ _ _ _ _ 1 ty)sfit).
 pose(grades:=transitive _ _ _ _(Payment.within _ _ _ _ _ 2 ty)sfit).
 eapply (LambdaDegree.construct G z pd pf pb A ha t ht B proof (Succ base) Q tags W P V H L K D E);
 [exact tagger|exact top|exact children|exact receiving|exact rfit|exact six|exact labels|exact vfit|exact lfit| | | | |].
 - intros [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]];apply successor_right;
   first[exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 n)qfit)|
    exact(transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G GExtend D A))dom)|
    exact(transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G GExtend E(z 9)))grades)|
    exact(transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.second_bound G GExtend D A))dom)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 a)qfit)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 b)qfit)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 4 ty)sfit)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 5 ty)sfit)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 3 ty)sfit)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 a)qfit)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 b)qfit)|apply zero|destruct i;apply zero].
 - apply successor_right;exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 label)yfit).
 - apply ArithmeticSuccessorDeductions.successor_monotone;exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 a)qfit).
 - exact(move_clause _ _ _ _ _ _ raw receiving inc facts).
 - apply and_intro;[exact(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ raw receiving inc six0 six sv ty)|
   exact(SeedRows.label_copy _ _ _ _ _ _ _ labels0 labels yl label)].
Qed.
Print Assumptions from_body.
