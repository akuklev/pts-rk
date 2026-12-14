(** The operator slot is a physical rule-5 proof and the operand slot is
    the old rule-6 child.  The family proof comes from the operator itself. *)
From Stdlib Require Import List.
From ManuscriptFormationOperator Require Family Physical Application.
From ManuscriptFormationGraph Require CutApplication CutCollect RuleGraph.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFundedSource Require Fees.
From ManuscriptFundedReplay Require Dispatch.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition site (a:env) body i:=nth i[a 0;a 1;a 2;a 3;a 4;a 5;binary TLam(a 4)body;a 7;a 8]Zero.
Definition operator W R V H (a:env) body payload children i:=
 nth i[W;R;V;H;a 0;a 1;a 4;a 5;body;payload;children]Zero.
Theorem application G W R V H Q S b U K a body payload children q
 (x:=site a body)(e:=operator W R V H a body payload children)(p:=Physical.stamp e)
 (c:=Application.code x p q)(base:=CutApplication.fixed W R V H Q S b c U K)
 (others:Dispatch.remaining)(raw:derives G(model W R(Succ W)))
 (fund:derives G(CutCollect.available base))(fees:derives G(Fees.conditions base))
 (off:derives G(ArithmeticOffsetShiftProgram.model U S(Succ Q)K(Succ U)))
 (guard:derives G(RuleGraph.guard W R RuleGraph.application x))
 (fn:derives G(fact R(Succ W)Tree[p;Physical.label e]))
 (arg:derives G(fact R(Succ W)Tree[q;tj(a 0)(a 1)(a 7)(a 4)])):
 derives G(CutApplication.result W Q S V H(a 0)(a 1)(a 8)c).
Proof.
 pose(wb:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G W)(and_left _ _ _ fees)).
 pose(space:=and_right _ _ _(and_right _ _ _ fund)).
 pose(wq:=transitive _ _ _ _ wb(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)(and_left _ _ _ space))).
 pose(room:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ wq)(and_left _ _ _(and_right _ _ _ space))).
 pose(parts:=Physical.from_tree G e raw(and_left _ _ _(and_right _ _ _ fund))room fn).
 exact(Family.from_parts G W R V H Q S b U K x p q others raw fund fees off guard parts arg).
Qed.
Print Assumptions application.
