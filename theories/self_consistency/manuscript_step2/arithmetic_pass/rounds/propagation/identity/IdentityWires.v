From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallArguments ArithmeticDiscreteOrder ArithmeticMaximumFunctionality
 ArithmeticNaturalFunctionality ArithmeticSubstitutionVariableValues ArithmeticShiftCancellation.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction TypingViews.
From ManuscriptArithmeticPass Require DegreeProgram PassRows PassFunction LinkFunction Workspace.
From ManuscriptPassLabels Require CertificateLabels ZeroPass.
From ManuscriptArithmeticPass Require PassStep BetaRows.
From ManuscriptPassPreservation Require Frozen Firing.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
Local Abbreviation var:=TypingProgram.var. Local Abbreviation lam:=TypingProgram.lam. Local Abbreviation ap:=TypingProgram.ap.

Definition stable G V W R H d u h:=forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall x y c,
 derives J(DegreeProgram.table(rn f V)(rn f W)(rn f R)(rn f H))->derives J(RawViews.old(rn f W)(rn f R))->
 derives J(DegreeProgram.pass(rn f V)(rn f H)(rn f d)(rn f u)(rn f h)x y c)->derives J(Eq c Zero).
Lemma at_zero_count G V W R H d u h x y (P:derives G(DegreeProgram.pass V H d u h x y Zero)):stable G V W R H d u h.
Proof. intros J f m z v c M raw Q;pose proof(m _ P)as p;unfold DegreeProgram.pass in p;rewrite fact_rename in p.
 exact(r _ _ _ (r _ _ _ (PassFunction.pass_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ M raw Q p))).
Qed.
Lemma frozen G V W R H d sh a b h:stable G V W R H d(DegreeProgram.form(Frozen.shape_of sh)a b)h.
Proof. intros J f m x y c M raw P;rewrite RawViews.form_ren in P.
 exact(r _ _ _ (r _ _ _ (Frozen.outputs _ _ _ _ _ _ sh _ _ _ _ _ _ M P))). Qed.
Lemma lambda_count G V W R H d A idx h x y c
 (M:derives G(DegreeProgram.table V W R H))(P:derives G(DegreeProgram.pass V H d(lam A(var idx))h x y c)):
 derives G(Eq c Zero).
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Tree _ _ M P);intros k ok op J f a m E C rec orig.
 destruct(PassFunction.dormant k)eqn:sleep.
 - destruct(PassFunction.dormant_shape k a sleep) as [_ [_ z]]. pose proof(E 5)as count;rewrite z in count;exact(symmetry _ _ _ count).
 - destruct(PassFunction.active_kind k op sleep)as [->| ->].
   + pose proof(E 1)as head;cbn [DegreeProgram.project DegreeProgram.pass_args nth] in head.
     unfold lam,var in head;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in head.
     pose(child:=PassFunction.change_inputs _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
      (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ head)(eq_reflexivity _ _)(rec 0 _ _ eq_refl)).
     pose proof(m _ M) as mm;rewrite PassRows.table_ren in mm.
     pose(z:=Frozen.outputs J(rn f V)(rn f W)(rn f R)(rn f H)(a 0)Frozen.variable_head(rn f idx)Zero(a 4)(a 5)(a 6)(a 7)mm child).
     exact(transitivity _ _ _ _ (symmetry _ _ _ (E 5))(r _ _ _ (r _ _ _ z))).
   + pose proof(E 1)as head;cbn [DegreeProgram.project DegreeProgram.pass_args nth] in head.
     unfold lam in head;rewrite ArithmeticBinaryConstructors.binary_rename in head.
     apply false_elim;exact(LinkFunction.different J DegreeProgram.app DegreeProgram.lambda _ _ _ _ ltac:(discriminate) head).
Qed.
Definition conclusion x y c u h:=And(Eq x u)(And(Eq y h)(Eq c(Succ Zero))).
Theorem positive G V W R H d A idx tag u h x y c
 (M:derives G(DegreeProgram.table V W R H))(raw:derives G(RawViews.old W R))
 (N:derives G(fact R(Succ W)Natural[idx;Zero]))(stable_u:stable G V W R H d u h)
 (P:derives G(DegreeProgram.pass V H d(ap(lam A(var idx))u)(ap(lam tag(var idx))h)x y c))(pos:derives G(Le(Succ Zero)c)):
 derives G(conclusion x y c u h).
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Tree _ _ M P);intros k ok op J f a m E cond rec orig.
 destruct(PassFunction.dormant k)eqn:sleep.
 - destruct(PassFunction.dormant_shape k a sleep) as [_ [_ z]]. pose proof(E 5)as count;rewrite z in count.
   apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|eapply right_equality;[apply symmetry;exact count|exact(m _ pos)]].
 - destruct(PassFunction.active_kind k op sleep)as [->| ->].
   + pose proof(E 1)as head;cbn [DegreeProgram.project DegreeProgram.pass_args nth] in head;unfold ap in head;rewrite ArithmeticBinaryConstructors.binary_rename in head.
     apply false_elim;exact(LinkFunction.different J DegreeProgram.lambda DegreeProgram.app _ _ _ _ ltac:(discriminate)head).
   + pose proof(E 1)as s;pose proof(E 2)as h';cbn [DegreeProgram.project DegreeProgram.pass_args nth] in s,h'.
     unfold ap,lam,var in s,h';rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in s,h'.
     pose(opr:=PassFunction.change_inputs _ _ _ _ _ _ _ _ _ _ _ _ (E 0)(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ s)
      (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ h')(rec 0 _ _ eq_refl)).
     pose(arg:=PassFunction.change_inputs _ _ _ _ _ _ _ _ _ _ _ _ (E 0)(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ s)
      (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ h')(rec 1 _ _ eq_refl)).
     pose proof(m _ M)as mm;rewrite PassRows.table_ren in mm. pose proof(m _ raw)as rr;unfold RawViews.old in rr;rewrite model_rename in rr.
     pose(nf:=lambda_count _ _ _ _ _ _ _ _ _ _ _ _ mm opr).
     pose(nu:=stable_u J f m _ _ _ mm rr arg).
     pose(fn:=ZeroPass.no_change _ _ _ _ _ _ _ _ _ _ _ mm opr nf).
     pose(ar:=ZeroPass.no_change _ _ _ _ _ _ _ _ _ _ _ mm arg nu).
     assert(total:derives J(Eq(rn f c)(a 13))).
     { eapply transitivity;[apply symmetry;exact(E 5)|]. eapply transitivity;[apply addition_right,addition;[exact nu|exact nf]|].
       eapply transitivity;[apply addition_right,arithmetic,addition_zero|apply arithmetic,addition_zero]. }
     pose(link:=rec 2 _ _ eq_refl).
     assert(one:derives J(Eq(a 13)(Succ Zero))) by (apply ArithmeticMaximumFunctionality.antisymmetric;
        [exact(PassStep.limit_flag _ _ _ _ _ _ _ _ _ _ _ _ _ mm link)|eapply right_equality;[exact total|exact(m _ pos)]]).
     assert(hit:derives J(DegreeProgram.link(rn f V)(rn f H)(rn f d)(lam(rn f A)(var(rn f idx)))(lam(rn f tag)(var(rn f idx)))
       (rn f u)(rn f h)(rn f x)(rn f y)(Succ Zero))).
     { eapply(ArithmeticFactTransport.transport _ _ _ _ [a 0;a 5;a 6;a 8;a 9;a 11;a 12;a 13]);[|exact link].
       exact(E 0,(l _ _ _ fn,(r _ _ _ fn,(l _ _ _ ar,(r _ _ _ ar,(E 3,(E 4,(one,tt)))))))). }
     pose(out:=Firing.fired _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm hit).
     pose proof(m _ N)as n;rewrite fact_rename in n.
     exact(and_intro _ _ _ (ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ rr n(l _ _ _ out))
       (and_intro _ _ _ (ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ rr n(r _ _ _ out))
        (transitivity _ _ _ _ total one))).
Qed.
Print Assumptions positive.

