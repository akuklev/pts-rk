From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallArguments ArithmeticDiscreteOrder ArithmeticMaximumFunctionality
 ArithmeticNaturalFunctionality ArithmeticSubstitutionVariableValues ArithmeticShiftCancellation.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction TypingViews.
From ManuscriptArithmeticPass Require DegreeProgram PassRows PassFunction LinkFunction Workspace.
From ManuscriptPassLabels Require CertificateLabels ZeroPass.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticTermTowerBounds ArithmeticNumericConstructors.
From ManuscriptPassPreservation Require Frozen.
From ManuscriptPassLabels Require LabelViews.
From ManuscriptRoundPropagation Require Actions Bank Room.
From ManuscriptIdentityRound Require Export IdentityWires IdentityTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
Local Abbreviation var:=TypingProgram.var. Local Abbreviation lam:=TypingProgram.lam. Local Abbreviation ap:=TypingProgram.ap.

Local Abbreviation vx:=(var Zero).
Local Abbreviation cert:=IdentityTyping.certificate.
Definition subject A u:=ap(lam A vx)u.
Definition marks tag h:=ap(lam tag vx)h.
Lemma operand_label G V K a b A B u q fn h (M:derives G(CertificateLabels.model V K))
 (P:derives G(CertificateLabels.row V K(cert a b A B u q)(ap fn h))):derives G(CertificateLabels.row V K q h).
Proof.
 eapply(LabelViews.inspect _ _ _ _ _ _ M P);intros k J f z move C H child.
 destruct k;rewrite IdentityTyping.certificate_ren in C;unfold IdentityTyping.certificate in C;
 try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact C];discriminate].
 pose(code:=ArithmeticTreeDeductions.unary_injective _ CApplication _ _ C).
 pose(cq:=LabelViews.component _ _ _ 7 code eq_refl).
 unfold ap in H;rewrite ArithmeticBinaryConstructors.binary_rename in H.
 unfold CertificateLabels.row;rewrite fact_rename;eapply(ArithmeticFactTransport.transport _ _ _ _ [z 7;z 9]);[|exact(child 1 _ _ eq_refl)].
 exact(cq,(ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ H,tt)).
Qed.
Lemma operand_pair G p bank a b A B u q s tag h (M:derives G(Bank.models bank))
 (P:derives G(Actions.pair p bank(cert a b A B u q)s(marks tag h))):derives G(Actions.pair p bank q u h).
Proof.
 pose(R:=l _ _ _ M);pose(V:=l _ _ _ (r _ _ _ M));pose(L:=l _ _ _ (r _ _ _ (r _ _ _ M))).
 exact(and_intro _ _ _ (IdentityTyping.operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R V(l _ _ _ P))
  (operand_label _ _ _ _ _ _ _ _ _ _ _ L(r _ _ _ P))).
Qed.
Definition selected G v bank (F:derives G(Actions.fixed v bank))(M:derives G(Bank.models bank)):
 derives G(fact(bank 1)(Succ(bank 0))Natural[Zero;Zero]).
Proof.
 apply(ArithmeticNumericConstructors.zero G(bank 0)(bank 1)(l _ _ _ M)).
 eapply right_equality;[apply symmetry;exact(l _ _ _ F)|].
 eapply transitive;[exact(Workspace.pay G (invoke Natural [Zero;Zero])(fun _=>Zero)v ltac:(vm_compute;lia)(fun _=>zero _ _))|].
 apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Definition paid p bank v q x y c:=And(Le q v)(And(Actions.pair p bank q x y)(Eq c(Succ Zero))).
Local Abbreviation local:=Actions.local.
Theorem preserve G p v bank H k a b A B u q tag h x y c
 (prior:Actions.prior G p v(cert a b A B u q)k(subject A u)(marks tag h)x y c)
 (site:derives G(local p v bank H(cert a b A B u q)k(subject A u)(marks tag h)x y c))
 (at_rest:IdentityWires.stable G(bank 0)(bank 0)(bank 1)H(Succ k)u h)
 (pos:derives G(Le(Succ Zero)c)):derives G(paid p bank v q x y c).
Proof.
 destruct prior as [old oldm fit oldrows w R R' P covered raw scs scl physical].
 pose(past:=operand_pair _ _ _ _ _ _ _ _ _ _ _ _ oldm(l _ _ _ oldrows)).
 pose(fix0:=l _ _ _ site);pose(mm:=l _ _ _ (r _ _ _ site));pose(hist:=r _ _ _ (r _ _ _ site)).
 pose(M:=l _ _ _ hist);pose(edge:=l _ _ _ (r _ _ _ hist));pose(ev:=r _ _ _ (r _ _ _ (r _ _ _ hist))).
 pose(now:=operand_pair _ _ _ _ _ _ _ _ _ _ _ _ mm(l _ _ _ ev)).
 pose(wires:=IdentityWires.positive _ _ _ _ _ _ _ Zero _ _ _ _ _ _ M(l _ _ _ mm)(selected _ _ _ fix0 mm)at_rest edge pos).
 apply and_intro;[exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 (l _ _ _ past))(l _ _ _ (r _ _ _ fit)))|apply and_intro;[apply and_intro|exact(r _ _ _ (r _ _ _ wires))]].
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [p 0;p 1;p 2;q;u;p 3;p 4]);[|exact(l _ _ _ now)].
   repeat split;first[apply eq_reflexivity|apply symmetry;exact(l _ _ _ wires)|exact tt].
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [q;h]);[|exact(r _ _ _ now)].
   exact(eq_reflexivity _ _,(symmetry _ _ _ (l _ _ _ (r _ _ _ wires)),tt)).
Qed.
Theorem frozen G p v bank H k a b A B sh z t q tag h x y c
 (prior:Actions.prior G p v(cert a b A B (DegreeProgram.form(Frozen.shape_of sh)z t)q)k(subject A(DegreeProgram.form(Frozen.shape_of sh)z t))(marks tag h)x y c)
 (site:derives G(local p v bank H(cert a b A B(DegreeProgram.form(Frozen.shape_of sh)z t)q)k
 (subject A(DegreeProgram.form(Frozen.shape_of sh)z t))(marks tag h)x y c))(pos:derives G(Le(Succ Zero)c)):derives G(paid p bank v q x y c).
Proof. exact(preserve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prior site (IdentityWires.frozen _ _ _ _ _ _ sh z t h)pos). Qed.
Print Assumptions operand_pair.
Print Assumptions preserve.
Print Assumptions frozen.

