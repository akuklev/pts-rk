(** The actual rule-6 parent, its converted operator and its abstraction
    operand. Both product codomains contain the bound variable in an
    application. Neither child certificate at the application is an input. *)
From Stdlib Require Import List.
From ManuscriptDependentApplication Require Action Source Children Write.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceTyping Require PhysicalWrites.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Arguments Write.old_six {G e x a t D E ac bc A FF FF' cp cq i j r S J Y N W R V H L K M O U Z'}.
Local Arguments Write.old_marks {G e x a t D E ac bc A FF FF' cp cq i j r S J Y N W R V H L K M O U Z'}.
Local Arguments Write.raw {G e x a t D E ac bc A FF FF' cp cq i j r S J Y N W R V H L K M O U Z'}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Section High.
Variables (G:list formula)(e:nat->term)(tags c d C s T x l:term)(a t oa ot la lt:nat->term).
Variables D E ac bc Kraw Kfull FF FF' old pre pb A b u er i j r S J Y N W R V H L K:term.
Variables F F' hf C0 pf h base U0 Z M O U Z' budget:term.
Let n:=a 2. Let Q:=e 0. Let P:=e 1.
Let B:=Action.body Kfull. Let domain:=Children.lambda_type lt B.
Let target:=TypingProgram.prod ac bc domain(Action.body FF').
Let cp:=Children.converted old target pre A b u. Let cq:=Children.abstraction lt B pb.
Definition result:=And(Le(Succ(Succ Zero))i)
 (And(Eq(a 4)(binary TPi(la 4)(Action.body Kraw)))
  (And(fact P(Succ Q)Tree[ot 8;ej(oa 0)(oa 1)(oa 5)(oa 6)(unary TSort(oa 7))])
   (Write.packet e tags d C T x l a t D E ac bc domain FF FF' cp cq i j r V H L K F hf C0 pf h))).
Theorem from_sites
 (app:CaseContext.site G e tags c d C s T x l SubjectTags.application_case a t)
 (conv:CaseContext.site G e tags(t 7)(a 0)(a 1)(a 6)(binary TPi(a 4)(a 5))(t 9)(t 10)SubjectTags.conversion_case oa ot)
 (lam:CaseContext.site G e tags(t 8)(a 0)(a 1)(a 7)(a 4)(t 11)(t 12)SubjectTags.lambda_case la lt)
 (shape:derives G(Eq(la 5)(Action.body Kraw)))
 (src:Source.data G e tags c a t F F' FF hf C0 bc pf h base j U0 Z)
 (svc:Write.receiver G e x a t D E ac bc domain FF FF' cp cq i j r S J Y N W R V H L K M O U Z')
 (cf:derives G(Le(PhysicalWrites.width budget)S))(lf:derives G(Le(PhysicalWrites.width budget)Y))
 (beta:Children.beta_data G e ot S J Y N n D E budget old target pre r A b u er)
 (body:Children.lambda_data G e la lt S J Y N n D E budget B pb i):derives G result.
Proof.
 pose(operator:=Children.operator G e tags _ _ _ _ _ _ _ oa ot S J Y N n D E budget
  (Write.old_six svc)(Write.old_marks svc)cf lf old target pre r A b u er conv beta).
 pose(operand:=Children.operand G e tags _ _ _ _ _ _ _ la lt S J Y N n D E budget
  (Write.old_six svc)(Write.old_marks svc)cf lf B pb i(Write.raw svc)lam body).
 pose(installed:=Write.from_children G e tags c d C s T x l a t D E ac bc domain FF FF' cp cq i j r S J Y N W R V H L K
  F F' hf C0 pf h base U0 Z M O U Z' app src svc(and_right _ _ _ operator)(and_right _ _ _ operand)).
 destruct(CaseContext.fields lam)as [_ [_ [_ dom]]].
 pose(eq:=ArithmeticEquality.transitivity _ _ _ _ (symmetry _ _ _ dom)
  (ArithmeticBinaryConstructors.binary_equal _ _ _ _ _ _(eq_reflexivity _ _)shape)).
 exact(and_intro _ _ _ (and_left _ _ _ operand)(and_intro _ _ _ eq(and_intro _ _ _ (and_left _ _ _ operator)installed))).
Qed.
End High.
Print Assumptions from_sites.
