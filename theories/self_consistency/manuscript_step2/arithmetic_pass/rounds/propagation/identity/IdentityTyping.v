From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallArguments ArithmeticDiscreteOrder ArithmeticMaximumFunctionality
 ArithmeticNaturalFunctionality ArithmeticSubstitutionVariableValues ArithmeticShiftCancellation.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction TypingViews.
From ManuscriptArithmeticPass Require DegreeProgram PassRows PassFunction LinkFunction Workspace.
From ManuscriptPassLabels Require CertificateLabels ZeroPass.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticTypedSourceApplicationRules.
From ManuscriptArithmeticTyping Require HeadFacts.
From ManuscriptPassPreservation Require VariableContext VariablePremises.
From ManuscriptPassLabels Require LabelViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
Local Abbreviation var:=TypingProgram.var. Local Abbreviation lam:=TypingProgram.lam. Local Abbreviation ap:=TypingProgram.ap.

Local Abbreviation typed:=GradeInduction.typed.
Local Abbreviation node:=TypingProgram.node.
Local Abbreviation vx:= (var Zero).
Definition operator a b A B:=node CAbstraction[a;b;A;vx;B;VariablePremises.proof_of Zero].
Definition certificate a b A B u q:=node CApplication[a;b;A;B;lam A vx;u;operator a b A B;q].
Definition shifted W R A B:=fact R(Succ W)Shift[Zero;A;B].
Definition actual W R A B g ag:=And(shifted W R A B)(Eq g ag).
Lemma actual_ren W R A B g ag f:rename_formula f(actual W R A B g ag)=actual(rn f W)(rn f R)(rn f A)(rn f B)(rn f g)(rn f ag).
Proof. unfold actual,shifted;cbn [rename_formula];rewrite fact_rename;reflexivity. Qed.
Lemma zero_number G W R i (M:derives G(RawViews.old W R))(N:derives G(fact R(Succ W)Natural[Zero;i])):derives G(Eq i Zero).
Proof. eapply or_elim;[exact(ArithmeticNaturalFunctionality.natural_view _ _ _ _ _ _ M N)|eapply and_right,here|].
 apply false_elim;eapply ArithmeticNaturalFunctionality.positive_zero;[apply under;exact M|apply here]. Qed.
Lemma newest G V H W R n D E A B g ag (raw:derives G(RawViews.old W R))(M:derives G(TypingProgram.model V R(Succ W)H))
 (C:derives G(typed V H(Succ n)(TypingProgram.extend D A)(TypingProgram.extend E ag)(VariablePremises.proof_of Zero)vx B g)):
 derives G(actual W R A B g ag).
Proof.
 eapply(VariablePremises.variable _ _ _ _ _ _ _ _ _ _ _ _ M C);intros J f m i wf grd ix lu;rewrite actual_ren.
 pose proof(m _ raw)as rr;unfold RawViews.old in rr;rewrite model_rename in rr.
 pose proof(m _ M)as mm;rewrite TypingViews.model_ren in mm.
 unfold TypingProgram.extend in grd,lu;rewrite ArithmeticBinaryConstructors.binary_rename in grd,lu.
 pose(iz:=zero_number _ _ _ _ rr ix);apply and_intro.
 - apply(VariableContext.head_type _ _ _ (rn f D) _ _ rr). eapply(ArithmeticFactTransport.transport _ _ _ _ [TypingProgram.extend(rn f D)(rn f A);i;rn f B]);[|exact lu].
   exact(eq_reflexivity _ _,(iz,(eq_reflexivity _ _,tt))).
 - apply(VariableContext.head_grade _ _ _ _ _ (rn f E) _ _ mm).
   eapply(ArithmeticFactTransport.transport _ _ _ _ [TypingProgram.extend(rn f E)(rn f ag);i;rn f g]);[|exact grd].
   exact(eq_reflexivity _ _,(iz,(eq_reflexivity _ _,tt))).
Qed.
Lemma operator_ren a b A B f:rn f(operator a b A B)=operator(rn f a)(rn f b)(rn f A)(rn f B).
Proof. unfold operator;rewrite LabelViews.code_ren;reflexivity. Qed.
Lemma certificate_ren a b A B u q f:rn f(certificate a b A B u q)=
 certificate(rn f a)(rn f b)(rn f A)(rn f B)(rn f u)(rn f q).
Proof. unfold certificate;rewrite LabelViews.code_ren;cbn [map];rewrite operator_ren;unfold lam;rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Ltac literal F :=
 let code:=fresh "code" in pose proof(F 3)as code;cbn [TypingProgram.head_row TypingProgram.typing snd nth] in code;
 first[rewrite operator_ren in code;unfold operator in code|rewrite certificate_ren in code;unfold certificate in code];
 try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact code];discriminate].
Lemma operator_type G V H W R n D E a b A B s T rank ag g (raw:derives G(RawViews.old W R))(M:derives G(TypingProgram.model V R(Succ W)H))
 (N:derives G(fact R(Succ W)Natural[a;ag]))(N':derives G(fact R(Succ W)Natural[b;g]))
 (Q:derives G(typed V H n D E(operator a b A B)s T rank)):derives G(actual W R A B g ag).
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ TypingViews.types _ _ _ TypingViews.type_group TypingViews.type_family M Q).
 intros k ok;destruct k;cbn in ok;try solve[exfalso;intuition discriminate];intros J f z m F C O;literal F.
 pose(eq:=ArithmeticTreeDeductions.unary_injective _ CAbstraction _ _ code).
 pose(field:=fun j=>LabelViews.component _ _ _ j eq eq_refl).
 pose proof(m _ raw)as rr;unfold RawViews.old in rr;rewrite model_rename in rr.
 pose proof(m _ M)as mm;rewrite TypingViews.model_ren in mm.
 pose proof(m _ N)as nx;pose proof(m _ N')as ny;rewrite fact_rename in nx,ny.
 assert(numa:derives J(fact(rn f R)(Succ(rn f W))Natural[rn f a;z 9])).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [z 3;z 9]);[exact(field 0,(eq_reflexivity _ _,tt))|exact(O 0 _ _ eq_refl)]. }
 assert(numb:derives J(fact(rn f R)(Succ(rn f W))Natural[rn f b;z 10])).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [z 4;z 10]);[exact(field 1,(eq_reflexivity _ _,tt))|exact(O 1 _ _ eq_refl)]. }
 assert(child:derives J(typed(rn f V)(rn f H)(Succ(z 0))(TypingProgram.extend(z 1)(z 5))(TypingProgram.extend(z 2)(z 9))
  (VariablePremises.proof_of Zero)vx(z 7)(z 10))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [Succ(z 0);TypingProgram.extend(z 1)(z 5);TypingProgram.extend(z 2)(z 9);z 8;z 6;z 7;z 10]);
   [exact(eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(field 5,(field 3,(eq_reflexivity _ _,(eq_reflexivity _ _,tt)))))))|exact(C 0 _ _ eq_refl)]. }
 pose(Y:=newest _ _ _ _ _ _ _ _ _ _ _ _ rr mm child).
 rewrite actual_ren;apply and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;z 5;z 7]);[exact(eq_reflexivity _ _,(field 2,(field 4,tt)))|exact(l _ _ _ Y)].
 - eapply transitivity;[exact(ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ rr ny numb)|].
   eapply transitivity;[exact(r _ _ _ Y)|exact(ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ rr numa nx)].
Qed.
Theorem operand G V H W R n D E a b A B u q s T g (raw:derives G(RawViews.old W R))(M:derives G(TypingProgram.model V R(Succ W)H))
 (Q:derives G(typed V H n D E(certificate a b A B u q)s T g)):derives G(typed V H n D E q u T g).
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ TypingViews.types _ _ _ TypingViews.type_group TypingViews.type_family M Q).
 intros k ok;destruct k;cbn in ok;try solve[exfalso;intuition discriminate];intros J f z m F C O;literal F.
 pose(eq:=ArithmeticTreeDeductions.unary_injective _ CApplication _ _ code).
 pose(field:=fun j=>LabelViews.component _ _ _ j eq eq_refl).
 pose proof(m _ raw)as rr;unfold RawViews.old in rr;rewrite model_rename in rr. pose proof(m _ M)as mm;rewrite TypingViews.model_ren in mm.
 assert(N:derives J(fact(rn f R)(Succ(rn f W))Natural[rn f a;z 11])).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [z 3;z 11]);[exact(field 0,(eq_reflexivity _ _,tt))|exact(O 0 _ _ eq_refl)]. }
 assert(N':derives J(fact(rn f R)(Succ(rn f W))Natural[rn f b;z 12])).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [z 4;z 12]);[exact(field 1,(eq_reflexivity _ _,tt))|exact(O 1 _ _ eq_refl)]. }
 assert(fn:derives J(typed(rn f V)(rn f H)(z 0)(z 1)(z 2)(operator(rn f a)(rn f b)(rn f A)(rn f B))(z 7)
  (TypingProgram.prod(z 3)(z 4)(z 5)(z 6))(z 13))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [z 0;z 1;z 2;z 9;z 7;TypingProgram.prod(z 3)(z 4)(z 5)(z 6);z 13]);[|exact(C 0 _ _ eq_refl)].
   repeat split;first[apply eq_reflexivity|exact(field 6)|exact tt]. }
 pose(Y:=operator_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rr mm N N' fn).
 assert(sh:derives J(shifted(rn f W)(rn f R)(z 5)(z 6))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;rn f A;rn f B]);[exact(eq_reflexivity _ _,(symmetry _ _ _ (field 2),(symmetry _ _ _ (field 3),tt)))|exact(l _ _ _ Y)]. }
 pose(T0:=ArithmeticShiftCancellation.cancel _ _ _ Zero (z 8)(z 5)(z 6)(z 14)rr sh (O 3 _ _ eq_refl)).
 unfold typed;rewrite fact_rename;eapply(ArithmeticFactTransport.transport _ _ _ _ [z 0;z 1;z 2;z 10;z 8;z 5;z 11]);[|exact(C 1 _ _ eq_refl)].
 exact(F 0,(F 1,(F 2,(field 7,(field 5,(transitivity _ _ _ _ (symmetry _ _ _ T0)(F 5),
   (transitivity _ _ _ _ (symmetry _ _ _ (r _ _ _ Y))(F 6),tt))))))).
Qed.
Print Assumptions operand.

