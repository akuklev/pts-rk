(** The four allocation widths are closed arithmetic terms. Keep numeral
    arguments and sharing in encoded pairs opaque when crossing a binder. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticArgumentPruning
 ArithmeticRawSubstitutionModelSyntax ArithmeticSerializationBounds ArithmeticTermTowerBounds.
From ManuscriptWeakHead Require Import ScopedEvaluation.
From ManuscriptArithmeticPass Require DegreeProgram Workspace.
From ManuscriptArithmeticEquations Require AgreementOriginalInputs AgreementNames AgreementScope EquationProgram.
From ManuscriptArithmeticTyping Require TypingProgram SixCode.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require Quotation.
From ManuscriptHigherApplication Require ExampleTerms PhysicalPass Certificates HigherApplication RawServices DomainCodes Realized.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition closed (t:term):=shift_term t=t.
Lemma lit c:closed(literal c).
Proof. apply AgreementOriginalInputs.literal_ren. Qed.
Lemma num n:closed(numeral n).
Proof. apply ArithmeticCallSyntax.numeral_rename. Qed.
Lemma next x:closed x->closed(Succ x). Proof. exact(f_equal Succ (x:=shift_term x)(y:=x)). Qed.
Lemma plus x y:closed x->closed y->closed(Add x y).
Proof. intros a b;exact(f_equal2 Add a b). Qed.
Lemma pair x y:closed x->closed y->closed(pair_term x y).
Proof. unfold closed,shift_term;rewrite ArithmeticCallSyntax.pair_rename;intros -> ->;reflexivity. Qed.
Lemma unary0 t x:closed x->closed(unary t x).
Proof. intro h;apply pair;[apply num|exact h]. Qed.
Lemma binary0 t x y:closed x->closed y->closed(binary t x y).
Proof. intros a b;apply unary0,pair;assumption. Qed.
Lemma qs op xs:Forall closed xs->closed(invoke op xs).
Proof. intro h;unfold closed,shift_term;rewrite ArithmeticCallSyntax.invoke_rename;f_equal;induction h as [|x xs hx _ ih];cbn [map];[reflexivity|exact(f_equal2 cons hx ih)]. Qed.
Lemma sum xs:Forall closed xs->closed(Quotation.sum xs).
Proof. induction 1;[reflexivity|apply plus;assumption]. Qed.
Lemma seqcode xs:Forall closed xs->closed(codes xs).
Proof. induction 1;[apply num|apply pair;assumption]. Qed.
Local Ltac solve_terms:=repeat lazymatch goal with
 | |- Forall _ []=>constructor | |- Forall _ (_::_)=>constructor
 | |- closed Zero=>reflexivity | |- closed (Succ _)=>apply next
 | |- closed (Add _ _)=>apply plus | |- closed (invoke _ _)=>apply qs
 | |- closed (numeral _)=>apply num | |- closed (literal _)=>apply lit
 | |- closed (atom _)=>apply num | |- closed (nc _)=>apply lit
 | |- closed (unary _ _)=>apply unary0 | |- closed (binary _ _ _)=>apply binary0
 | |- closed (TypingProgram.node _ _)=>apply unary0,seqcode
 | |- closed (codes _)=>apply seqcode | |- closed (Quotation.sum _)=>apply sum
 | |- closed (SixCode.wire _)=>apply lit | |- closed (SixCode.erased _)=>apply lit
 | |- closed (Quotation.labelled _)=>apply lit | |- closed (AgreementNames.quoted_term _)=>apply lit
 end.
Lemma shift_fee n(t:Term nat n):closed(RawServices.shift_fee t).
Proof. induction t;cbn [RawServices.shift_fee];apply plus;
 first[unfold RawServices.address;solve [solve_terms]|apply num|apply plus;assumption]. Qed.
Lemma raw_nat n:closed(RawServices.price(RawServices.natural n)).
Proof. apply num. Qed.
Lemma raw_max a b:closed(RawServices.price(RawServices.maximum a b)).
Proof. change (rename_term S(Workspace.price(numeral(Nat.max a b)))=Workspace.price(numeral(Nat.max a b)));unfold Workspace.price;
 rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma raw_beta n b u:closed(RawServices.price(RawServices.beta n b u)).
Proof. unfold RawServices.beta;cbn [RawServices.price];unfold closed,shift_term;
 rewrite ArithmeticRawSubstitutionModelSyntax.target_rename;unfold AgreementScope.scope_width;
 rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma raw_lookup c t:closed(RawServices.price(RawServices.lookup c t)).
Proof. cbn [RawServices.lookup RawServices.price];apply plus.
 - apply qs;solve_terms.
 - apply plus;[unfold closed,shift_term;rewrite ArithmeticSerializationBounds.limit_rename,AgreementOriginalInputs.literal_ren;reflexivity|apply shift_fee].
Qed.
Theorem raw:closed Realized.raw_budget.
Proof. unfold Realized.raw_budget;apply plus;apply sum;unfold Realized.donors,DomainCodes.donors;cbn [map];
 repeat lazymatch goal with |- Forall _ _=>constructor | |- closed (RawServices.price(RawServices.natural _))=>apply raw_nat | |- closed (RawServices.price(RawServices.maximum _ _))=>apply raw_max | |- closed (RawServices.price(RawServices.beta _ _ _))=>apply raw_beta | |- closed (RawServices.price(RawServices.lookup _ _))=>apply raw_lookup | |- closed (RawServices.price(RawServices.shift _))=>apply shift_fee end. Qed.

Local Ltac pass_forms:=cbv beta iota zeta delta [PhysicalPass.budget PhysicalPass.stages PhysicalPass.fee PhysicalPass.head
 PhysicalPass.regs PhysicalPass.idrow PhysicalPass.binder PhysicalPass.approw PhysicalPass.hit
 PhysicalPass.d PhysicalPass.z PhysicalPass.a0 PhysicalPass.a2 PhysicalPass.aw PhysicalPass.vw
 PhysicalPass.tag PhysicalPass.vh PhysicalPass.ah PhysicalPass.fb PhysicalPass.fh PhysicalPass.ex PhysicalPass.eh
 PhysicalPass.gn PhysicalPass.gh PhysicalPass.total PhysicalPass.bcount PhysicalPass.icount PhysicalPass.count
 PhysicalPass.output PhysicalPass.output_marks DegreeProgram.operation DegreeProgram.project DegreeProgram.form DegreeProgram.stay
 DegreeProgram.pass_args DegreeProgram.link_args SubjectTags.grades
 TypingProgram.sort TypingProgram.var TypingProgram.lam TypingProgram.ap map nth fst snd].
Theorem passes:closed(PhysicalPass.budget PhysicalPass.stages).
Proof. pass_forms;solve_terms. Qed.

Lemma certificate n D s T g (J:@judgment n D s T g):closed(SixCode.certificate J).
Proof. induction J;cbn [SixCode.certificate TypingProgram.node];solve_terms;assumption. Qed.
Lemma type_context n (D:telescope n):closed(SixCode.type_context D).
Proof. induction D;[apply num|apply binary0;[assumption|apply lit]]. Qed.
Lemma grade_context n (D:telescope n):closed(SixCode.grade_context D).
Proof. induction D;[apply num|apply binary0;[assumption|apply num]]. Qed.
Local Ltac solve_six:=solve_terms;first[apply certificate|apply type_context|apply grade_context].
Lemma labels_closed n D s T g (J:@judgment n D s T g):closed(Quotation.cost J).
Proof. induction J;cbv beta iota zeta delta [Quotation.cost Quotation.fee Quotation.values];solve_terms;
 first[apply certificate|assumption]. Qed.
Theorem labels:closed HigherApplication.budget.
Proof. unfold HigherApplication.budget;solve_terms;apply labels_closed. Qed.
Local Ltac six_forms:=cbv beta iota zeta delta [Realized.six_budget Certificates.budget Certificates.stages Certificates.trace
 Certificates.contexts Certificates.newest Certificates.register Certificates.regs Certificates.head Certificates.fee
 ExampleTerms.source_proof ExampleTerms.operator_proof ExampleTerms.exposed_proof ExampleTerms.body_proof
 ExampleTerms.argument_proof ExampleTerms.value_proof ExampleTerms.residual_proof
 DomainCodes.budget DomainCodes.stages DomainCodes.base DomainCodes.first DomainCodes.second DomainCodes.square
 SixCode.rule_of SixCode.locals TypingProgram.head_row TypingProgram.prod TypingProgram.node
 TypingProgram.er TypingProgram.wf TypingProgram.typing TypingProgram.grade_at
 TypingProgram.sort TypingProgram.var TypingProgram.lam TypingProgram.ap TypingProgram.extend
 TypingProgram.pi_code TypingProgram.universe TypingProgram.tuple TypingProgram.dummy
 EquationProgram.request List.app map nth fst snd].
Theorem six:closed Realized.six_budget.
Proof. six_forms;solve_six. Qed.
