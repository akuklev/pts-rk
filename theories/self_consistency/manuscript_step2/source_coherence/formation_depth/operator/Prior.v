(** One original application consumes the previous regularity result at its
    operator slot, including that result's internally selected sort grade. *)
From Stdlib Require Import Lists.List.
From ManuscriptFormationOperator Require Application.
From ManuscriptFormationGraph Require CutApplication CutCollect RuleGraph CutWalk.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFundedSource Require Fees.
From ManuscriptFundedReplay Require Dispatch.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw B R:=(model B R(Succ B)).
Theorem application G F W0 R0 W1 R1 V1 H1 W R V H Q S b U K a p q
 (c:=Application.code a p q)(base:=CutApplication.fixed W R V H Q S b c U K)
 (others:Dispatch.remaining)(source:derives G(raw W0 R0))(prior:derives G(raw W1 R1))(height:derives G(Depth.model V1 H1))
 (common:derives G(raw W R))(w0:le G W0 W)(w1:le G W1 W)(v1:le G V1 V)
 (fund:derives G(CutCollect.available base))(fees:derives G(Fees.conditions base))
 (off:derives G(ArithmeticOffsetShiftProgram.model U S(Succ Q)K(Succ U)))
 (guard:derives G(RuleGraph.guard W0 R0 RuleGraph.application a))
 (formation:derives G(CutApplication.result F W1 R1 V1 H1(a 0)(a 1)(binary TPi(a 4)(a 5))p))
 (operand:derives G(fact R0(Succ W0)Tree[q;tj(a 0)(a 1)(a 7)(a 4)])):
 derives G(CutApplication.result W Q S V H(a 0)(a 1)(a 8)c).
Proof.
 eapply(Application.read _ _ _ _ _ _ _ _ _ _ _ formation);intros J f m g _ op.
 rewrite CutApplication.result_ren;unfold c;rewrite Application.code_ren.
 pose proof(m _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(m _ operand)as arg;rewrite fact_rename in arg;cbn [rename_term map] in arg;rewrite ArithmeticTypedSourceTreeViews.tj_rename in arg.
 pose proof(m _ off)as offset;rewrite ArithmeticOffsetShiftProgram.model_rename in offset.
 pose proof(m _ fees)as bill;unfold base in bill;rewrite Fees.moved in bill.
 change (derives J(Fees.conditions(CutApplication.fixed(rn f W)(rn f R)(rn f V)(rn f H)(rn f Q)(rn f S)(rn f b)(rn f c)(rn f U)(rn f K)))) in bill.
 pose proof(m _ fund)as funding;unfold base in funding;rewrite CutApplication.fixed_resources in funding.
 unfold c in bill,funding;rewrite Application.code_ren in bill,funding.
 pose proof(m _ height)as dim;rewrite Depth.model_ren in dim.
 pose proof(m _ source)as src;rewrite model_rename in src.
 pose proof(m _ prior)as aux;rewrite model_rename in aux.
 pose proof(m _ common)as dst;rewrite model_rename in dst.
 rewrite ArithmeticBinaryConstructors.binary_rename in op.
 exact(Application.with_grade J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (act f a)g _ _ others src aux dim dst
  (m _ w0)(m _ w1)(m _ v1)funding bill offset gd op arg).
Qed.
Print Assumptions application.
