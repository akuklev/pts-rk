(** A literal grade-three run in prescribed arithmetic tables. Only the four
    model rows and numerical width bills are inputs. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerFacts.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels PassMachine.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram SixCode.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptHigherApplication Require ExampleTerms PhysicalPass Certificates HigherApplication RawServices DomainCodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation nilctx:=(StructuralCodes.Atom GEmpty).
Definition extend_code c (t:expr 0):=StructuralCodes.Pair(StructuralCodes.Atom GExtend)(StructuralCodes.Pair c(encode_term(full t))).
Local Abbreviation beta:= (RawServices.beta 0).
Local Abbreviation look c t:=(RawServices.lookup c(full (t:expr 0))).
Definition donors:=[
 RawServices.natural 0;RawServices.natural 1;RawServices.natural 2;RawServices.natural 3;
 RawServices.maximum 1 0;RawServices.maximum 2 1;RawServices.maximum 3 1;RawServices.maximum 1 3;
 beta(full ExampleTerms.exposed)(full ExampleTerms.base);
 beta(labels(select(ExampleTerms.exposed_proof(ScopedEvaluation.extend empty ExampleTerms.base 0))))(𝓤 0);
 beta(full ExampleTerms.body)(full ExampleTerms.argument);
 beta(labels(select(ExampleTerms.body_proof empty)))(labels(select(ExampleTerms.argument_proof empty)));
 beta(full ExampleTerms.exposed_type)(full ExampleTerms.base);
 beta(full ExampleTerms.first)(full ExampleTerms.argument);
 beta(full ExampleTerms.first)(full ExampleTerms.value);
 look nilctx ExampleTerms.first;look nilctx ExampleTerms.second;
 look(extend_code nilctx ExampleTerms.base)ExampleTerms.second;
 look nilctx ExampleTerms.base;look(extend_code nilctx ExampleTerms.second)ExampleTerms.base;
 look(extend_code(extend_code nilctx ExampleTerms.base)ExampleTerms.second)ExampleTerms.base].
Local Ltac choose_member:=unfold donors;cbn [map In];repeat first[left;reflexivity|right];reflexivity.
Lemma pass_covered w q:In w PhysicalPass.stages->In q(PhysicalPass.calls w)->In q(map RawServices.ask donors).
Proof. intro loc;cbn [PhysicalPass.stages In]in loc;repeat destruct loc as [<-|loc];try contradiction;intro m;
 cbn [PhysicalPass.calls DegreeProgram.original PhysicalPass.idrow PhysicalPass.binder PhysicalPass.approw PhysicalPass.hit
 PhysicalPass.regs fst snd nth List.app In]in m;repeat destruct m as [<-|m];try contradiction;choose_member. Qed.
Lemma typing_covered w q:In w Certificates.stages->In q(Certificates.calls w)->In q(map RawServices.ask donors).
Proof. intro loc;cbn [Certificates.stages Certificates.trace Certificates.contexts Certificates.newest
 ExampleTerms.source_proof ExampleTerms.operator_proof ExampleTerms.exposed_proof ExampleTerms.body_proof
 ExampleTerms.value_proof ExampleTerms.argument_proof ExampleTerms.residual_proof List.app In]in loc;
 repeat destruct loc as [<-|loc];try contradiction;intro m;
 cbn [Certificates.calls TypingProgram.original Certificates.register Certificates.regs SixCode.rule_of SixCode.locals fst snd nth In]in m;
 repeat destruct m as [<-|m];try contradiction;choose_member.
Qed.
Definition raw_budget:=Add(RawServices.cost donors)(RawServices.cost DomainCodes.donors).
Definition six_budget:=Add Certificates.budget DomainCodes.budget.
Theorem checked G W R P F V H L K
 (raw:derives G(model W R(Succ W)))(pass_model:derives G(DegreeProgram.table P W R F))
 (six:derives G(TypingProgram.model V R(Succ W)H))(marks:derives G(CertificateLabels.model L K))
 (raw_room:derives G(Le raw_budget W))(pass_room:derives G(Le(PhysicalPass.budget PhysicalPass.stages)P))
 (six_room:derives G(Le six_budget V))(label_room:derives G(Le HigherApplication.budget L)):
 derives G(HigherApplication.result P F V H L K).
Proof.
 pose(use_row:=RawServices.deliver G W R donors raw(RawServices.left _ _ _ _ raw_room)).
 apply(HigherApplication.checked G W R P F V H L K pass_model six marks pass_room
 (RawServices.left _ _ _ _ six_room)label_room).
 - intros w sw q member;apply use_row,(pass_covered w q sw member).
 - intros w sw q member;apply use_row,(typing_covered w q sw member).
 - exact(DomainCodes.from_models G W R V H raw six(RawServices.right _ _ _ _ raw_room)(RawServices.right _ _ _ _ six_room)).
Qed.
Print Assumptions checked.
