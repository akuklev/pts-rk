(** Select one borrowed output before any query for its full tag, at the
    exact height remaining after constructing the physical context child. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticCallSyntax.
From ManuscriptFullCutWalk Require Site.
From ManuscriptFullCutObserver Require Schema Tables.
From ManuscriptFullCutSelected Require Context Raised AtKey.
From ManuscriptFormationGraph Require CutFrames CutRequests CutState CutBranches RuleGraph.
From ManuscriptFundedStructural Require Stage.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedVariable Require Visit Hit.
From ManuscriptShiftHandler Require Handler.
From ManuscriptShiftInduction Require Borrowed Selected Emit.
From ManuscriptShiftSchema Require Models.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation weak:=ManuscriptShiftSchema.Schema.K.
Local Abbreviation cut:=ManuscriptFullCutObserver.Schema.K.
Local Abbreviation input G e v s a ps:=(ManuscriptFullCutWalk.Site.site G Tables.X true e v s RuleGraph.variable a ps).
Local Abbreviation answer e v s:=(Selected.answer cut e(v 0)(v 1)(v 3)s).

Theorem from_context G e v s a ps n g tape w m p h (site:input G e v s a ps)
 (D:Stage.data G RuleGraph.variable true e v s a ps n g tape w m)
 (hit:derives G(Eq(a 5)(w 5)))
 (ctx:derives G(CutState.stored e(cj(w 2)(w 3))p h))(credit:derives G(Le(Add h(e 11))s)):
 derives G(answer e v s).
Proof.
 pose proof(ManuscriptFullCutWalk.Site.extra site)as bank;rewrite Tables.applied in bank.
 pose(bounds:=and_right _ _ _(CutBranches.bounds _ _ _ _ _ _ (Stage.ready D))).
 pose(room:=transitive _ _ _ _ bounds(CutBranches.cap_width _ _ (Stage.setup D))).
 assert(extra:derives G(subst_formula e Models.X))by(rewrite Models.applied;exact(Tables.weak _ _ bank)).
 pose(layout:=and_intro _ _ _ (and_intro _ _ _ (Stage.history D)(Stage.syntax D))
   (Frame.validate _ _ _ _ _ (Stage.num D)(Stage.context_row D))).
 pose(raised:=Borrowed.run G weak Models.X e w tape (RuleGraph.label RuleGraph.variable a)
  (v 3)(v 6)n g(w 16)(w 17)(e 11)p h ManuscriptShiftSchema.Schema.bounded_K Handler.all extra
  (Stage.geometry D)(Stage.setup D)(Stage.fees D)(Stage.roots D)layout(Depth.crossings(Visit.decoded D))
  (Raised.subject D hit)(and_right _ _ _(Hit.offsets _ _ _ _ _ _ _ _ _ _ _ D hit))
  (and_right _ _ _(and_right _ _ _(and_right _ _ _(Stage.setup D))))ctx(transitive _ _ _ _ credit bounds)).
 pose(label:=ArithmeticEquality.symmetry _ _ _(and_left _ _ _(and_right _ _ _(and_right _ _ _(Visit.seen D))))).
 pose(got:=Emit.retarget G weak e _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)label
  (transitive _ _ _ _ credit room)raised).
 eapply(Selected.read _ _ _ _ _ _ _ _ got);intros J f q height mv stored paid weakly;rewrite Selected.moved.
 pose(d:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv D).
 pose(old:=ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ mv site).
 pose proof(ManuscriptFullCutWalk.Site.extra old)as tables;rewrite Tables.applied in tables.
 apply(Selected.put _ _ _ _ _ _ _ q height stored(transitive _ _ _ _ paid(mv _ credit))(mv _ room)).
 exact(AtKey.at_hit _ _ _ _ _ _ _ _ _ _ _ _ _ d(mv _ hit)(ManuscriptFullCutWalk.Site.arity old)tables
  (ManuscriptFullCutWalk.Site.key old)(ManuscriptFullCutWalk.Site.label old)stored weakly).
Qed.

Theorem answer_at G e v s a ps n g tape w m (site:input G e v s a ps)
 (D:Stage.data G RuleGraph.variable true e v s a ps n g tape w m)
 (hit:derives G(Eq(a 5)(w 5))):derives G(answer e v s).
Proof.
 eapply(Context.open_child D);intros J f mv p h ctx credit;rewrite Selected.moved.
 unfold cj in ctx;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticCallSyntax.pair_rename in ctx.
 exact(from_context _ _ _ _ _ _ _ _ _ _ _ _ _
   (ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ mv site)(Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv D)
   (mv _ hit)ctx credit).
Qed.
Print Assumptions answer_at.
