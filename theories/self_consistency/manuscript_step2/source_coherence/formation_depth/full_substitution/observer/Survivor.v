(** The physical surviving alternative fixes the numeral to write before
    construction of the variable node and its full-cut observation. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedVariable Require View Visit Replay ContextChild Pricing CutLookup.
From ManuscriptFundedApplication Require Payment.
From ManuscriptFundedStructural Require Stage.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppTips CutAppBase CutBranches CutPlan RuleGraph.
From ManuscriptShiftInduction Require Selected Emit.
From ManuscriptFullCutWalk Require Site History Donor Replay.
From ManuscriptFullCutObserver Require Handler Tables Seal Schema.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax
 ArithmeticTypedSourceApplicationRules ArithmeticNumericFiniteModel ArithmeticFusedLookupIndex ArithmeticPairDeductions
 ArithmeticArgumentPruning ArithmeticIndexBump ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.variable.
Local Abbreviation CS:=ManuscriptFullCutObserver.Schema.K.
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation fresh:=ManuscriptFundedVariable.Replay.fresh.
Theorem at_credit G e v s a ps n g tape w m code j t
 (site:Site.site G Tables.X true e v s node a ps)
 (D:Stage.data G node true e v s a ps n g tape w m)
 (past:derives G(History.past Seal.observer e s))
 (step:derives G(Eq(Succ t)s))
 (bump:derives G(ArithmeticIndexBump.bump(w 5)j(a 5)))
 (changed:derives G(Eq(w 16)(unary TVar code)))
 (index:derives G(row e Natural[code;j])):
 derives G(Selected.answer CS e(v 0)(v 1)(v 3)s).
Proof.
 pose(setup:=Stage.setup D);pose(geo:=Stage.geometry D);pose(fees:=Stage.fees D).
 pose(dst:=Stage.dest D);pose(num:=Stage.num D);pose(ctx:=Stage.context_row D).
 pose(trace:=Stage.history D);pose(seen:=Visit.seen D);pose(old:=Visit.orig D).
 pose(lookup:=CutLookup.at_site G e v s a ps n g tape w m j D bump).
 pose(rng:=ArithmeticFusedLookupIndex.bound _ _ _ _ _ _ _ dst ctx lookup).
 pose(tip:=CutAppTips.certified _ _ _ _ _ _ geo setup trace).
 pose(d:=CutAppBase.field _ _ w 2 ltac:(lia)tip);pose(dc:=CutAppBase.field _ _ w 3 ltac:(lia)tip).
 destruct(Pricing.wires G true e w a tape(v 6)(v 3)setup geo fees trace old seen)as [subject classifier].
 pose(written:=left_equality _ _ _ _ changed subject).
 pose(ic:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G(atom TVar)code))written).
 pose(value:=fun x y (r:derives G(row e Natural[x;y]))=>ArithmeticNumericFiniteModel.natural_value_bound
   G _ _ x y dst(and_left _ _ _ r)(and_right _ _ _ r)).
 pose(md:=transitive _ _ _ _(value _ _ num)d);pose(ij:=transitive _ _ _ _(value _ _ index)ic).
 set(b:=fresh w m code j).
 assert(eq:derives G(Eq(RuleGraph.label node b)(v 3))).
 { eapply ArithmeticEquality.transitivity;[eapply ArithmeticTypedSourceApplicationRules.tj_equal;[apply eq_reflexivity|apply eq_reflexivity|apply ArithmeticEquality.symmetry;exact changed|apply eq_reflexivity]|].
   exact(ArithmeticEquality.symmetry _ _ _(and_left _ _ _(and_right _ _ _(and_right _ _ _ seen)))). }
 assert(guard:derives G(RuleGraph.guard(e 5)(e 6)node b)).
 { unfold RuleGraph.guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_variable
    make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas].
   rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn[map subst_term].
   repeat first[exact num|exact ctx|exact index|exact lookup|apply eq_reflexivity|apply and_intro]. }
 assert(fit:ManuscriptArithmeticPass.Workspace.small G b(e 7)).
 { intros [|[|[|[|[|[|[|i]]]]]]];unfold b,fresh;cbn[nth];first[exact d|exact dc|exact md|exact ic|exact ij|exact classifier|apply zero|destruct i;apply zero]. }
 pose(cap:=and_right _ _ _(CutBranches.bounds _ _ _ _ _ _ (Stage.ready D))).
 eapply(Emit.retarget _ _ _ _ _ _ _ _ _ _(Site.key site)(Site.label site)eq(transitive _ _ _ _ cap(CutBranches.cap_width _ _ setup))).
 eapply(Emit.write G CS e node a b ps t s(and_left _ _ _ setup)fit (right_equality _ _ _ _ step(reflexive _ _))cap guard).
 - exact(and_intro _ _ _ rng(eq_reflexivity _ _)).
 - intros [|i] child at_child;[|destruct i;discriminate];inversion at_child;subst child.
   destruct(Stage.children D 0 ltac:(cbn;lia)) as [src dep].
   eapply(ManuscriptFullCutWalk.Replay.child G Seal.observer true _ _ _ _ _ _ _ (Stage.ready D)past src dep step).
   exact(ContextChild.port G true e v s w tape a _ m setup geo fees (Stage.ready D)(Stage.fields D)trace
   (Depth.crossings(Visit.decoded D)) seen num ctx src).
 - eapply(Handler.survivor G e v s a ps b n(w 5)site guard).
   + exact(and_left _ _ _(Stage.roots D)).
   + exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(Depth.alignment(Visit.decoded D))(and_left _ _ _ old)).
   + exact bump.
Qed.
Theorem from_case G e v s a ps n g tape w m code j
 (site:Site.site G Tables.X true e v s node a ps)
 (D:Stage.data G node true e v s a ps n g tape w m)
 (past:derives G(History.past Seal.observer e s))
 (bump:derives G(ArithmeticIndexBump.bump(w 5)j(a 5)))
 (changed:derives G(Eq(w 16)(unary TVar code)))
 (index:derives G(row e Natural[code;j])):
 derives G(Selected.answer CS e(v 0)(v 1)(v 3)s).
Proof.
 eapply(Payment.open_clock G s _ (Payment.clock _ _ _ _ _ _ _ (Stage.ready D)(snd(Stage.children D 0 ltac:(cbn;lia))))).
 intros J f t mv0 step;rewrite Selected.moved.
 pose proof(mv0 _ bump) as bu;rewrite ArithmeticIndexBump.bump_rename in bu.
 pose proof(mv0 _ changed) as eq0;change (derives J(Eq(rename_term f(w 16))(rename_term f(unary TVar code)))) in eq0;rewrite ArithmeticArgumentPruning.unary_rename in eq0.
 pose proof(mv0 _ index) as num;rewrite fact_rename in num.
 exact(at_credit _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ mv0 site)
  (Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D)
  (ManuscriptFullCutWalk.Donor.history_move _ _ _ _ _ _ mv0 past)step bu eq0 num).
Qed.
Print Assumptions from_case.
