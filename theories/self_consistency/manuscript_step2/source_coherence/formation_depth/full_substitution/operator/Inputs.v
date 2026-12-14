(** Expose the original operand and the measured family selected by the
    operator's regularity induction hypothesis. The cut price is paid by
    the application code, even when the chosen family proof exceeds it. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require MeasuredRow Children ProductRows ProductGeneration.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationHeight Require Depth DepthView Original.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticSourceModelWitnesses ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation U:=(unary TSort).
From ManuscriptFullCutOperator Require Witness Generation.
From ManuscriptFormationGraph Require Application CutCodomain RuleGraph.
From ManuscriptFundedEntrance Require Original.
From PTSrk.SelfConsistency Require Import ArithmeticHornInstanceSyntax ArithmeticCheckerRules ArithmeticNaturalFunctionality.
Local Abbreviation env_for:=ManuscriptFormationGraph.Application.env_for.
From ManuscriptFullCutOperator Require Rows.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Definition source W R V H c (a t w:env) Q S b U K:=
 CutCodomain.window W R V H Q S b c(t 8)(a 0)(a 1)(a 4)(w 0)(a 7)(a 5)(w 3)U K.
Theorem original G W R V H c T a t w h Q S b U K
 (model0:derives G(model W R(Succ W)))(rows:Rows.data G W R V H c T a t w h):
 derives G(Original.data(source W R V H c a t w Q S b U K)(w 1)(w 5)).
Proof.
 destruct rows as [app prod _ _ _ _ _ _ _ _ num sn gr].
 unfold RuleGraph.guard in app,prod;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_product
 ArithmeticCheckerRules.rule_application make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in app,prod;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in app,prod.
 pose(idx:=ArithmeticNaturalFunctionality.natural_unique G W R (a 0) (a 2)(w 1)model0(and_left _ _ _ app)num).
 pose(sc:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ app)))))).
 pose(change:=two_equal _ _ _ _ _ _ _ _ idx(eq_reflexivity _ _)sc).
 exact(and_intro _ _ _ num(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ prod))
  (and_intro _ _ _ change(and_intro _ _ _ sn gr)))).
Qed.
Print Assumptions original.
