(** The signed operator and the paid component reads belong to the first
    selected application. Its physical frame supplies both child edges. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticBinaryConstructors ArithmeticCapturedBinderRows ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticDevelopedCompactPackage ArithmeticDevelopedIndexedRead
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedPhysicalOperandJoint ArithmeticDevelopedPhysicalOperandTransport
 ArithmeticDevelopedPhysicalOperandWorker ArithmeticDevelopedQueryInclusion ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedRootCallee
 ArithmeticDevelopedRootProductHistory ArithmeticDevelopedSelectedBeta ArithmeticDevelopedSelectedContractum ArithmeticDevelopedSignedNormal
 ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSweptClassifier ArithmeticDevelopedTerminalGrades
 ArithmeticEquality ArithmeticFactTransport ArithmeticFusedCompactVariableOrigin ArithmeticFusedDomainQuotation
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterfaceUse
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyTree
 ArithmeticFusedOperandScene ArithmeticFusedOperandStamp ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedRetainedCalleeFormation ArithmeticFusedReturnGradeInduction ArithmeticFusedSelectedIndexedPosition
 ArithmeticFusedSelectedOperandLookup ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedTypedMark
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicZeroSweep ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticLiftedCopyBridge ArithmeticLiftedPassBeta ArithmeticLiftedPassConstructors ArithmeticLiftedPassEdges
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticOriginalApplicationOccurrences ArithmeticParallelPassBounds ArithmeticPolynomialWorkerScope
 ArithmeticProjectedRawInput ArithmeticProjectedSweepWindow ArithmeticRankedRedexCases ArithmeticRankedRedexProgram
 ArithmeticSelectedLambdaComparison ArithmeticSelectedStampWitness ArithmeticSourceLocations ArithmeticSourceModelWitnesses
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTermTowerBounds ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceTransfer ArithmeticTypingRowDescent ArithmeticUniformContractumSupply
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepProvenance ArithmeticUniformSweepSite.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSelectedIndexedEndpoint ArithmeticDevelopedRootProductSite.
From PTSrk.SelfConsistency Require Import ArithmeticCallCongruence ArithmeticRankedLookupInterfaces ArithmeticLiftedPassFunctionality ArithmeticDevelopedRegisteredTyping ArithmeticUniformSweepBeta ArithmeticRankStampWitness ArithmeticDevelopedBookedRead ArithmeticCapturedLiteralEntry.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCrossModel ArithmeticDevelopedRootReadReturn ArithmeticDiscreteOrder ArithmeticDevelopedRegisteredBeta ArithmeticDevelopedRestoredRead ArithmeticDevelopedBodyBudget ArithmeticDevelopedComponentChecker ArithmeticUniformStampObservers ArithmeticGuardedHeadStorePath ArithmeticSuperdevelopmentBinder ArithmeticOffsetSubstitutionSetup ArithmeticParallelPassObservation ArithmeticObservedPassScope ArithmeticParallelPassViewSyntax ArithmeticOccurrenceCopyDescent ArithmeticDevelopedRootOperand ArithmeticDevelopedFormedBeta ArithmeticDevelopedCallerFormation.
Module ArithmeticDevelopedSignedOperandReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation clocked := ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation site := ArithmeticUniformSweepSite.site.
Local Abbreviation app := ArithmeticRankedRedexProgram.Application.
Local Abbreviation src := ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation ctrl := ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation raw := ArithmeticProjectedRawInput.value.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation row := ArithmeticCapturedBinderRows.row.
Local Abbreviation obs := ArithmeticSelectedStampWitness.obs.
Local Abbreviation formed := ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation pi := (binary TPi).
Local Abbreviation srt := (unary TSort).
Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation inc := ArithmeticTypedSourceTransfer.includes.
Local Abbreviation rules R := (ArithmeticDevelopedIndexedRead.rules_at true(ArithmeticFusedSelectedIndexedEndpoint.located Zero Zero Zero)R).
Local Abbreviation seed := ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation included := ArithmeticDevelopedQueryInclusion.included.
Local Abbreviation target := ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation resources := ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp := ArithmeticFusedOperandStamp.row.
Local Abbreviation scene := ArithmeticFusedOperandScene.scene.
Local Abbreviation occ := ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation ord := ArithmeticTypingRowDescent.carrier.
Local Abbreviation prior := ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation lower := ArithmeticCapturedLowerEntry.row.
Local Abbreviation slots := ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation prices := ArithmeticDevelopedPhysicalOperandWorker.prices.
Local Abbreviation physical := ArithmeticDevelopedPhysicalOperandWorker.source_row.
Local Abbreviation paid := ArithmeticDevelopedPhysicalOperandTransport.receipt.
Local Abbreviation hist:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor.
Local Abbreviation op:=ArithmeticDevelopedRegisteredOperator.operator.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation graph:=ArithmeticLiftedPassRows.edge.
Local Abbreviation box:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run.
Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Abbreviation core R P:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked
 (ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate P)R)R)).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Opaque ArithmeticTermTowerBounds.iterate.

Definition coordinates (s r:nat->term) k:=nth k[r 6;r 7;r 2;r 3;s 6;r 10;r 11]Zero.

Lemma fixed_operator G X Z P0 w Q U D V T oh th p N E k c depth uf l n F L A t label
 (gr:derives G(grant X Z P0 w Q U D V T oh th))(loc:derives G(anchor X P0 w N E k c depth uf))
 (start:bounds G p depth uf l)(stop:bounds G p n F L)(path:derives G(hist p(key depth uf l)(key n F L)))
 (root:derives G(Eq n(w 3)))(initial:derives G(Eq l(w 6)))
 (tables:derives G(ArithmeticLiftedPassConstructors.tables(box p)))(left:derives G(graph p n F L(lam A t)label)):
 derives G(And(Eq(lam A t)F)(Eq label L)).
Proof.
 assert(fund:derives G(ArithmeticFusedSelectedPathStart.funded X P0 w))by(field gr).
 pose(id0:=ArithmeticDevelopedRootCallee.returned G X P0 w N E k c depth uf l p n F L(and_left _ _ _ fund)loc root start stop path).
 pose(term0:=symmetry _ _ _ (and_right _ _ _ id0)).
 pose(mark:=symmetry _ _ _ (transitivity _ _ _ _ (ArithmeticDevelopedOffsetInduction.same_label G p depth uf l n F L start stop path)initial)).
 assert(signed:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by(field gr).
 assert(models:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field gr).
 pose(depth0:=symmetry _ _ _ root).
 assert(origin:derives G(ArithmeticRankedRedexCases.entry(ArithmeticSelectedLambdaComparison.source X)Zero n F L(w 7)oh)).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ signed))))];eqs. }
 exact(ArithmeticFusedSymbolicZeroSweep.fixed G(ArithmeticSelectedLambdaComparison.source X)(box p)n F L(w 7)oh n(lam A t)label
   (and_left _ _ _ models)origin tables left).
Qed.

(** Construct the seven recorded beta fields from the very same pair
    of child edges, the raw body substitution, and the copied mark. *)
Lemma at_constructor G R P p q d old s r F Copy mark flag
 (call:site G(clocked R P)p q d(app old)s(r 9))(edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (children:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))(frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy mark flag))
 (stationary:derives G(And(Eq(lam(r 2)(r 3))(s 2))(Eq(r 4)(s 4)))):
 derives G(run(fields(box p)(s 3)(s 5)(r 14))(s 2)(s 4)(s 1)(r 9)mark(coordinates s r)).
Proof.
 pose(store:=ArithmeticLiftedPassInvariant.graphs G(core R P)p q(ArithmeticUniformSweepSite.enabled call)).
 pose(kids:=ArithmeticLiftedPassEdges.children G(core R P)p d(app old)s _ _ _ _ _ _ children).
 pose(actual:=ArithmeticUniformSweepBetaSource.returned G p old s d r F frame).
 pose(switch:=ArithmeticLiftedCopyBridge.raw_equations G p q old s r store edges).
 apply and_intro;[apply symmetry;exact(and_left _ _ _ stationary)|apply and_intro].
 - exact(transitivity _ _ _ _ (symmetry _ _ _ (and_right _ _ _ stationary))(and_left _ _ _ actual)).
 - apply and_intro;[exact(and_right _ _ _ kids)|apply and_intro].
   + eapply ArithmeticLiftedPassBeta.switch;[exact(and_right _ _ _ switch)|exact(and_left _ _ _ switch)|exact(ArithmeticUniformSweepBetaSource.contract G p old s d r F frame)].
   + exact(ArithmeticLiftedCopyBridge.fixed G p q old s d r F Copy mark flag store edges frame cp).
Qed.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation box0:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation fund_body:=ArithmeticDevelopedSignedNormal.price.

(** The genuine original caller reading gives the price in the recorded
    binder. All other constructor fields are the uniform frame's fields. *)
Theorem at_recorded G X Z P0 w Q U D V T oh th p N E k c depth uf l fn x Ty o
 R P q d old s r F Copy mark flag
 (gr:derives G(grant X Z P0 w Q U D V T oh th))(loc:derives G(anchor X P0 w N E k c depth uf))
 (caller:derives G(original X N E fn x Ty o))(chosen:derives G(pick(box0 w)c fn))
 (start:bounds G p depth uf l)(stop:bounds G p(s 1)(s 2)(s 4))
 (path:derives G(hist p(key depth uf l)(key(s 1)(s 2)(s 4))))
 (root:derives G(Eq(s 1)(w 3)))(initial:derives G(Eq l(w 6)))
 (call:site G(clocked R P)p q d(app old)s(r 9))(edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (children:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))(frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy mark flag)):
 derives G(And(Eq(r 14)(o 3))(And(op X Z(s 1)D(lam(r 2)(r 3))V(r 4))
  (run(fields(box p)(s 3)(s 5)(o 3))(s 2)(s 4)(s 1)(r 9)mark(coordinates s r)))).
Proof.
 pose(store:=ArithmeticLiftedPassInvariant.graphs G(core R P)p q(ArithmeticUniformSweepSite.enabled call)).
 pose(kids:=ArithmeticLiftedPassEdges.children G(core R P)p d(app old)s _ _ _ _ _ _ children).
 pose(fixed:=fixed_operator G X Z P0 w Q U D V T oh th p N E k c depth uf l(s 1)(s 2)(s 4)(r 2)(r 3)(r 4)
   gr loc start stop path root initial(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store)))(and_left _ _ _ kids)).
 pose(physical:=at_constructor G R P p q d old s r F Copy mark flag call edges children frame cp fixed).
 pose(signed:=ArithmeticDevelopedRegisteredOperator.at_path G X Z P0 w Q U D V T oh th p N E k c depth uf l(s 1)(s 2)(s 4)
   gr loc start stop path root initial).
 assert(fund:derives G(ArithmeticFusedSelectedPathStart.funded X P0 w))by(field gr).
 pose(back:=ArithmeticDevelopedRootCallee.returned G X P0 w N E k c depth uf l p(s 1)(s 2)(s 4)(and_left _ _ _ fund)loc root start stop path).
 pose(real_op:=transitivity _ _ _ _ (and_left _ _ _ fixed)(and_right _ _ _ back)).
 pose(real_mark:=transitivity _ _ _ _ (ArithmeticDevelopedOffsetInduction.same_label G p depth uf l(s 1)(s 2)(s 4)start stop path)initial).
 assert(md:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field gr).
 pose(shape:=ArithmeticFusedOccurrenceCopyHead.shape_at G true(w 5)(r 2)(r 3)(symmetry _ _ _ real_op)).
 pose(source:=ArithmeticDevelopedTerminalGrades.terminal G X P0 w N E k c depth uf fn x Ty o ltac:(field gr)(and_right _ _ _ (and_right _ _ _ md))ltac:(field gr)loc caller chosen shape).
 pose(header:=and_left _ _ _ (and_right _ _ _ physical)).
 pose(rd:=ArithmeticFusedOccurrenceCopyInterfaceUse.point G(ArithmeticSelectedLambdaComparison.source X)(w 3)(w 5)(w 6)
   (lam(r 2)(r 3))(bind(s 6)(r 14)(r 10)(r 11))(o 3)(o 5)real_op(transitivity _ _ _ _ (symmetry _ _ _ header)real_mark)source).
 pose(cost:=ArithmeticDevelopedSelectedBeta.price G(ArithmeticSelectedLambdaComparison.source X)(w 3)(r 2)(r 3)(s 6)(r 14)(r 10)(r 11)(o 3)(o 5)rd).
 apply and_intro;[exact cost|apply and_intro].
 - apply and_intro;[exact(and_left _ _ _ signed)|].
   eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ signed)];repeat first[split|exact tt|apply eq_reflexivity|exact(symmetry _ _ _ (and_left _ _ _ fixed))|exact(symmetry _ _ _ (and_right _ _ _ fixed))].
 - apply and_intro;[exact(and_left _ _ _ physical)|apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ physical))]].
   eapply transitivity;[exact header|];unfold bind;apply ArithmeticCallCongruence.pair_equal;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact cost]|apply eq_reflexivity].
Qed.
Theorem at_declaration G X Z P0 w Q U D V T oh th p N E k c depth uf l fn x Ty o
 R P q d old s r F Copy mark flag goal
 (gr:derives G(grant X Z P0 w Q U D V T oh th))(loc:derives G(anchor X P0 w N E k c depth uf))
 (caller:derives G(original X N E fn x Ty o))(chosen:derives G(pick(box0 w)c fn))
 (start:bounds G p depth uf l)(stop:bounds G p(s 1)(s 2)(s 4))
 (path:derives G(hist p(key depth uf l)(key(s 1)(s 2)(s 4))))
 (root:derives G(Eq(s 1)(w 3)))(initial:derives G(Eq l(w 6)))
 (call:site G(clocked R P)p q d(app old)s(r 9))(edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (children:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))(frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy mark flag))
 (type_nf:derives G(nf(obs X)(s 1)V))(price:derives G(fund_body(obs X)(Succ(s 1))(r 3)))
 (go:forall J f C ca cb,mv G J f->derives J(Eq(rn f V)(pi(rn f(r 2))C))->
 derives J(op(rx f X)(rn f Z)(rn f(s 1))(rn f D)(lam(rn f(r 2))(rn f(r 3)))(pi(rn f(r 2))C)(rn f(r 4)))->
 derives J(formed(obs(rx f X))(rn f(s 1))(rn f D)(rn f(r 2))(rn f(r 3))C ca(rn f(o 3))cb(rn f(o 5)))->
 derives J(run(fields(rr f(box p))(rn f(s 3))(rn f(s 5))(rn f(o 3)))(rn f(s 2))(rn f(s 4))(rn f(s 1))(rn f(r 9))(rn f mark)(rr f(coordinates s r)))->
 derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(same:=at_recorded G X Z P0 w Q U D V T oh th p N E k c depth uf l fn x Ty o R P q d old s r F Copy mark flag
   gr loc caller chosen start stop path root initial call edges children frame cp).
 pose(packet:=and_left _ _ _ (and_right _ _ _ same)).
 pose(physical:=and_right _ _ _ (and_right _ _ _ same)).
 assert(mm:derives G(conditions(obs X)))by(field gr).
 pose(md:=ArithmeticTypedSourceTransfer.joint _ _ mm).
 assert(self:derives G(inc(obs X)(obs X)))by(exact(and_intro _ _ _ md(and_intro _ _ _ md(and_intro _ _ _ (reflexive _ _)(reflexive _ _))))).
 eapply(ArithmeticDevelopedRootCallee.at_beta_entry G X Z P0 w Q U D V T oh th p(box p)N E k c depth uf l(s 1)(s 2)(s 4)fn x Ty o
   (s 3)(s 5)(r 9)mark(coordinates s r)(obs X)goal gr loc caller chosen start stop path physical root self).
 intros J f C ca cb m eq0 declaration child.
 change (derives J(Eq(rn f V)(pi(rn f(r 2))C)))in eq0.
 assert(ob:derives J(op(rx f X)(rn f Z)(rn f(s 1))(rn f D)(lam(rn f(r 2))(rn f(r 3)))(rn f V)(rn f(r 4)))).
 {pose proof(m _ packet)as row0;rewrite ArithmeticDevelopedRegisteredOperator.operator_ren,ArithmeticBinaryConstructors.binary_rename in row0;exact row0. }
 eapply(go J f C ca cb m eq0).
 - apply and_intro;[exact(and_left _ _ _ ob)|].
   eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ ob)];eqs.
 - apply and_intro.
   + eapply ArithmeticFactTransport.transport;[|exact(ltac:(lift m type_nf ArithmeticHereditaryNormalSyntax.normal_rename):derives J(nf(obs(rx f X))(rn f(s 1))(rn f V)))];eqs.
   + eapply imp_elim;[exact(and_right _ _ _ declaration)|lift m price ArithmeticDevelopedSignedNormal.price_ren].
 - lift m physical ArithmeticDevelopedFormedBeta.run_ren.
Qed.

Local Abbreviation advance:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.

(** The bounded raw checker may name its own result. Functionality of
    substitution identifies that result with this frame's contractum. *)
Definition frame_value G p old s d r F B out
 (frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (value:raw G B(s 1)Zero(r 6)(r 3)out):raw G B(s 1)Zero(r 6)(r 3)(r 9).
Proof.
 destruct value as [W raw0 result scoped bound].
 pose(eq0:=ArithmeticSubstitutionCrossModel.unique G(it 153 B)W(r 0)(r 1)Zero(r 6)(r 3)out(r 9)
  raw0(ArithmeticUniformSweepBetaSource.operation_model G p old s d r F frame)
  result(ArithmeticUniformSweepBetaSource.contract G p old s d r F frame)).
 refine(ArithmeticProjectedRawInput.Value G B(s 1)Zero(r 6)(r 3)(r 9)W raw0 _ _ _).
 - eapply ArithmeticFactTransport.transport;[|exact result];eqs.
 - exists (p 1),(p 3);split;[exact(and_left _ _ _ (ArithmeticUniformSweepBetaSource.observers G p old s d r F frame))|
   exact(ArithmeticUniformSweepBetaSource.dest_scope G p old s d r F frame)].
 - exact(ArithmeticOrderDeductions.left_equality _ _ _ _ eq0 bound).
Defined.

(** The client supplies the paid window, the typed read endpoint, its actual
    lower induction at the stamp, and a consumer for the component results. *)
Inductive payment G (X:ArithmeticSelectedStampWitness.settings) peak (pass s r:nat->term) d D C ca i cb j total value L0 H0 fee
 (head:exposed G(s 1)total value L0 H0 fee)(goal:formula):Type:=
 | Pay:forall K B e mid len v b result z h L body rawBody rawType W T Q F0 T0 R0 budget w path tick N Dst cost E
 (window:ArithmeticProjectedSweepWindow.paid G e mid len peak)(tables:derives G(ArithmeticParallelPassBounds.ready(dst peak)pass))
 (deadline:derives G(Le d len))(nn:derives G(Le (s 1)(src mid)))
 (physical:raw G(src mid)(s 1)Zero(r 6)(r 3)result)(cod:raw G(src mid)(s 1)Zero z C rawType)
 (model0:derives G(model W T(Succ W)))(copy:derives G(fact T(Succ W)Substitute[Zero;z;r 3;rawBody]))
 (mb:derives G(conditions B))
 (body_fund:derives G(ArithmeticDevelopedCompactPackage.funded peak B))(cod_fund:derives G(ArithmeticDevelopedCompactPackage.funded peak K))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius v K))
 (small:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds (obs X)(it 1150 v)))(limit:derives G(Le(normal_bound B)(it 2352 v)))
 (nb:derives G(Le(Succ(s 1))b))(tb:derives G(Le(r 3)b))
 (operand:derives G(read (obs X) (s 1)(r 6)h z))(endpoint:derives G(typed (obs X) (s 1) D z (r 2)))
 (literal:derives G(Eq z(binary TLam L body)))(scope:ArithmeticProjectedRawInput.scoped G (s 1) z)
 (res:resources G Q K (target F0 T0 R0) F0 T0 R0 budget w path)
 (prev:derives G(stamp Q K (target F0 T0 R0) F0 w path tick))(selected:derives G(scene Q F0 w path (s 1) Zero E D z))
 (fit:derives G(Le tick(ord Q)))(original:derives G(occ Q tick(Succ(s 1))E C(srt cb)))
 (larger:derives G(inc (obs X) (target F0 T0 R0)))(mn:derives G(inc (target F0 T0 R0) N))(prior0:derives G(prior (target F0 T0 R0) N(s 6)))
 (price:derives G(prices (obs X) K Dst cost b))(cbound:derives G(Le C b))
 (go:forall J f h1 y d1 V,mv G J f->
 derives J(lower(rename_parameters f N)(slots(rn f(s 1))(rn f D)(rn f z)(rn f(r 2))(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j))(rn f(r 3))(rn f rawBody)h1(rn f rawType)d1)->
 derives J(ty(rename_parameters f N)(rn f(s 1))(rn f D)y V)->
 derives J(paid(rename_parameters f Dst)(rn f cost)(rn f(s 1))(rn f(r 6))(rn f(r 3))(rn f(r 9))y)->
 derives J(paid(rename_parameters f Dst)(rn f cost)(rn f(s 1))(rn f(r 6))(rn f C)(rn f value)V)->ArithmeticDevelopedSweptClassifier.booked J
 (slots(rn f(s 1))(rn f D)(rn f z)(rn f(r 2))(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j))
 (rn f(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ head))
 (rn f(ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ head))
 (rn f(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ head))(it 2202(rn f cost))(rename_formula f goal)),
 payment G X peak pass s r d D C ca i cb j total value L0 H0 fee head goal.

Theorem spend G X Z R P R1 (inside:included seed R1) peak pass p d old s r F D C ca i cb j total value L0 H0 fee goal
 (q:=ctrl(dst peak)pass)(alg:ArithmeticUniformSweepProvenance.rules(clocked R P))(algorithm:rules R1)
 (call:site G(clocked R P)p q d(app old)s(r 9))(edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (children:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))(frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (packet:derives G(op X Z(s 1)D(lam(r 2)(r 3))(pi(r 2)C)(r 4)))
 (formation:derives G(formed(obs X)(s 1)D(r 2)(r 3)C ca i cb j))
 (adv:advance G(s 1)C(r 6)total value)(head:exposed G(s 1)total value L0 H0 fee)
 (bill:payment G X peak pass s r d D C ca i cb j total value L0 H0 fee head goal):derives G goal.
Proof.
 destruct bill as [K B e mid len v b result z h L body rawBody rawType W T Q F0 T0 R0 budget w path tick N Dst cost E
 window tables deadline nn physical cod model0 copy mb body_fund cod_fund room small limit nb tb operand endpoint literal scope res prev selected fit original larger mn prior0 price cbound go].
 eapply(ArithmeticDevelopedPhysicalOperandJoint.at_joint G K B X Z R P R1 inside e mid len peak pass p d old s r F
 v b D C z h ca i cb j L body rawBody rawType W T Q F0 T0 R0 budget w path tick N Dst cost E total value goal
 alg algorithm call edges children frame(and_left _ _ _ packet)(and_right _ _ _ packet)window tables deadline nn (frame_value G p old s d r F(src mid)result frame physical)cod model0 copy mb
 ltac:(field price)ltac:(field price)body_fund cod_fund room small limit ltac:(field price)ltac:(field price)
 nb tb formation operand endpoint literal scope res prev selected fit original larger mn prior0 price cbound adv).
 intros J f h1 y d1 V m lr ty0 subj cls.
 pose proof(m _ mn)as incl;rewrite ArithmeticTypedSourceTransfer.includes_rename in incl.
 assert(md:derives G(conditions Dst))by(field price).
 exact(ArithmeticDevelopedSweptClassifier.at_endpoint_models G(s 1)total value L0 H0 fee head J f(rename_parameters f N)(rename_parameters f Dst)
   (rn f D)(rn f z)(rn f(r 2))(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f(r 3))(rn f rawBody)h1(rn f rawType)d1(rn f(r 6))(rn f cost)
   (rename_formula f goal)m(and_left _ _ _ (and_right _ _ _ incl))ltac:(lift m md conditions_rename)lr cls(go J f h1 y d1 V m lr ty0 subj cls)).
Qed.
Local Abbreviation storepath:=ArithmeticGuardedHeadStorePath.path.
Local Abbreviation optional:=ArithmeticSuperdevelopmentBinder.observed.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Ltac carry h:=eapply ArithmeticFactTransport.transport;[|exact h];eqs.

Definition scope_depth G n m t (eq0:derives G(Eq n m))(s:ArithmeticProjectedRawInput.scoped G n t):ArithmeticProjectedRawInput.scoped G m t.
Proof. destruct s as [W [R [check sc]]];exists W,R;split;[exact check|carry sc]. Defined.
Definition advance_depth G n m C v total value (eq0:derives G(Eq n m))(adv:advance G n C v total value):advance G m C v total value.
Proof.
 destruct adv as [W R mr sub S T A ms md edge left right].
 refine(ArithmeticFusedSymbolicClassifierAdvance.Advanced G m C v total value W R mr sub S T A ms md _
 (scope_depth G n m total eq0 left)(scope_depth G n m value eq0 right));carry edge.
Defined.
Definition edge_depth G a b n m t u (eq0:derives G(Eq n m))(edge:derives G(optional a b n t u)):derives G(optional a b m t u).
Proof.
 eapply or_elim;[exact edge|apply or_left,here|apply or_right].
 eapply ArithmeticFactTransport.transport;[|apply here];repeat first[split|apply eq_reflexivity|exact tt|apply under;exact eq0].
Qed.
Definition path_depth G n m x u k y j (eq0:derives G(Eq n m))(path:storepath G n x u k y j):storepath G m x u k y j.
Proof.
 destruct path as [W R S T N V H A mr ms mn mh count edge head].
 refine(ArithmeticGuardedHeadStorePath.Path G m x u k y j W R S T N V H A mr ms mn mh count _ _);[carry edge|carry head].
Defined.
Definition expose_depth G n m total value L H fee (eq0:derives G(Eq n m))(head:exposed G n total value L H fee):exposed G m total value L H fee.
Proof.
 destruct head as [W N C A R T S Std ch l b c0 c1 c2 price0 hp dp bp l1 b1 count opath joint de be].
 destruct opath as [W1 R1 S1 T1 N1 V1 H1 A1 mr ms mn mh le0 se he].
 pose(next:=path_depth G n m value(pi l b)c0(pi l1 b1)count eq0
 (ArithmeticGuardedHeadStorePath.Path G n value(pi l b)c0(pi l1 b1)count W1 R1 S1 T1 N1 V1 H1 A1 mr ms mn mh le0 se he)).
 refine(ArithmeticFusedSymbolicResidualProduct.Exposed G m total value L H fee W N C A R T S Std ch l b c0 c1 c2 price0 _ _ _ l1 b1 count next joint _ _).
 - carry hp.
 - carry dp.
 - pose(es:=successor _ _ _ eq0);carry bp.
 - exact(edge_depth _ _ _ _ _ _ _ eq0 de).
 - exact(edge_depth _ _ _ _ _ _ _ (successor _ _ _ eq0)be).
Defined.

Record firing G R P peak pass p d old s r F:=Firing {
 called:site G(clocked R P)p(ctrl(dst peak)pass)d(app old)s(r 9);
 links:derives G(ArithmeticUniformSweepProvenance.call_edges(ctrl(dst peak)pass)old s r);
 sons:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r);
 physical_frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F }.
Lemma same_control G A p q u d k s y (same:forall i,q i=u i)(site0:site G A p q d k s y):site G A p u d k s y.
Proof.
 destruct site0 as [supply gate checked clauses cap parent before scoped real].
 constructor;try assumption.
 - unfold ArithmeticUniformSweepSite.supplied,ArithmeticParallelPassObservation.frame,ArithmeticObservedPassScope.cost,ArithmeticParallelPassViewSyntax.radius in supply|-*;
   repeat rewrite same in supply;exact supply.
 - rewrite <-(ArithmeticDevelopedBookedRead.gate_control _ _ _ _ same);exact gate.
 - unfold ArithmeticParallelPassObservation.obs,ArithmeticParallelPassObservation.same,ArithmeticParallelPassObservation.fixed,
    ArithmeticParallelPassObservation.plain,ArithmeticParallelPassObservation.actual in real|-*;repeat rewrite same in real;exact real.
Qed.
Lemma later G R P peak pass p d old s r F J f (m:mv G J f)(site0:firing G R P peak pass p d old s r F):
 firing J R P(rn f peak)(act f pass)(rr f p)(rn f d)old(rr f s)(rr f r)(ArithmeticOffsetSubstitutionSetup.rename_parameters f F).
Proof.
 destruct site0 as [call edges children frame].
 assert(same:forall i,rr f(ctrl(dst peak)pass)i=ctrl(dst(rn f peak))(act f pass)i)by exact(ArithmeticDevelopedBookedRead.control f peak pass).
 constructor.
 - eapply same_control;[exact same|exact(ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ m call)].
 - pose proof(m _ edges)as ed;rewrite ArithmeticLiftedPassEdges.call_edges_ren in ed.
   unfold ArithmeticUniformSweepProvenance.call_edges in ed|-*.
   rewrite (ArithmeticParallelPassViewSyntax.details_ext _ _ _ _ _ _ _ _ _ same) in ed;
    repeat rewrite same in ed;exact ed.
 - lift m children ArithmeticLiftedPassEdges.call_ren.
 - exact(ArithmeticUniformSweepBeta.lift G p old s d r F J f m frame).
Qed.
Lemma formed_up G J f X n D A t C ca i cb j(m:mv G J f)(h:derives G(formed(obs X)n D A t C ca i cb j)):
 derives J(formed(obs(rx f X))(rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f ca)(rn f i)(rn f cb)(rn f j)).
Proof.
 pose proof(m _ h)as cf;unfold formed,ArithmeticFusedRetainedCalleeFormation.certified in cf;cbn[rename_formula]in cf;
 rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren in cf;exact cf.
Qed.
Lemma signed_up G J f X Z n D A t C l(m:mv G J f)(h:derives G(op X Z n D(lam A t)(pi A C)l)):
 derives J(op(rx f X)(rn f Z)(rn f n)(rn f D)(lam(rn f A)(rn f t))(pi(rn f A)(rn f C))(rn f l)).
Proof. pose proof(m _ h)as row0;rewrite ArithmeticDevelopedRegisteredOperator.operator_ren,!ArithmeticBinaryConstructors.binary_rename in row0;exact row0. Qed.

(** The consumer supplies the induction and monetary bounds after the
    caller path has identified its real classifier substitution. *)
Definition funded G X peak pass s r d D C ca i cb j goal:=forall J f total value L H fee,mv G J f->
 advance J(rn f(s 1))(rn f C)(rn f(r 6))total value->forall head:exposed J(rn f(s 1))total value L H fee,
 payment J(rx f X)(rn f peak)(act f pass)(rr f s)(rr f r)(rn f d)(rn f D)(rn f C)(rn f ca)(rn f i)(rn f cb)(rn f j)
 total value L H fee head(rename_formula f goal).

Theorem at_trace G X Z R P R1 (inside:included seed R1) peak pass p d old s r F D C ca i cb j n0 k u L H arg fee goal
 (alg:ArithmeticUniformSweepProvenance.rules(clocked R P))(algorithm:rules R1)(fire:firing G R P peak pass p d old s r F)
 (level:derives G(Eq n0(s 1)))(signed:derives G(op X Z(s 1)D(lam(r 2)(r 3))(pi(r 2)C)(r 4)))
 (formation:derives G(formed(obs X)(s 1)D(r 2)(r 3)C ca i cb j))(pay:funded G X peak pass s r d D C ca i cb j goal):
 ArithmeticDevelopedRootProductHistory.traced G n0(r 6)C k u L H arg fee goal.
Proof.
 intros J f v l b total value m shift left right raw0 adv head.
 pose(new:=advance_depth J(rn f n0)(rn f(s 1))(rn f C)(rn f(r 6))total value(m _ level)adv).
 pose(view:=expose_depth J(rn f n0)(rn f(s 1))total value l b(rn f fee)(m _ level)head).
 destruct(later G R P peak pass p d old s r F J f m fire)as [call edges children frame].
 exact(spend J(rx f X)(rn f Z)R P R1 inside(rn f peak)(act f pass)(rr f p)(rn f d)old(rr f s)(rr f r)
  (ArithmeticOffsetSubstitutionSetup.rename_parameters f F)(rn f D)(rn f C)(rn f ca)(rn f i)(rn f cb)(rn f j)
  total value l b(rn f fee)(rename_formula f goal)alg algorithm call edges children frame
  (signed_up G J f X Z(s 1)D(r 2)(r 3)C(r 4)m signed)
  (formed_up G J f X(s 1)D(r 2)(r 3)C ca i cb j m formation)new view(pay J f total value l b(rn f fee)m new view)).
Qed.

Definition purchase:=ArithmeticDevelopedRootProductSite.purchase.
Local Abbreviation original_operand:=ArithmeticDevelopedRootOperand.input.
Local Abbreviation components:=ArithmeticDevelopedCallerFormation.data.
Definition at_prices G X Z N E x Ty (o s r:nat->term) D V peak pass d goal:=
 forall J f C ca cb,mv G J f->derives J(Eq(rn f V)(pi(rn f(r 2))C))->
 derives J(op(rx f X)(rn f Z)(rn f(s 1))(rn f D)(lam(rn f(r 2))(rn f(r 3)))(pi(rn f(r 2))C)(rn f(r 4)))->
 derives J(formed(obs(rx f X))(rn f(s 1))(rn f D)(rn f(r 2))(rn f(r 3))C ca(rn f(o 3))cb(rn f(o 5)))->
 forall H g dom cod,mv J H g->
 derives H(components(obs(rx g(rx f X)))(rn g(rn f N))(rn g(rn f E))(rn g(rn f x))(rn g(rn f(o 1)))(rn g(rn f(o 6)))(rn g(rn f(o 7)))(rn g(rn f Ty))(rn g(rn f(o 5)))dom cod)->
 funded H(rx g(rx f X))(rn g(rn f peak))(act g(act f pass))(rr g(rr f s))(rr g(rr f r))(rn g(rn f d))(rn g(rn f D))(rn g C)(rn g ca)(rn g(rn f(o 3)))(rn g cb)(rn g(rn f(o 5)))(rename_formula g(rename_formula f goal)).

Theorem at_firing G X Z P0 w Q U D V T oh th p N E k c depth uf l fn x Ty o
 R P R1 (inside:included seed R1) peak pass d old s r F Copy mark flag goal
 (gr:derives G(grant X Z P0 w Q U D V T oh th))(loc:derives G(anchor X P0 w N E k c depth uf))
 (caller:derives G(original X N E fn x Ty o))(chosen:derives G(pick(box0 w)c fn))
 (start:bounds G p depth uf l)(stop:bounds G p(s 1)(s 2)(s 4))
 (path:derives G(hist p(key depth uf l)(key(s 1)(s 2)(s 4))))
 (root:derives G(Eq(s 1)(w 3)))(initial:derives G(Eq l(w 6)))
 (alg:ArithmeticUniformSweepProvenance.rules(clocked R P))(algorithm:rules R1)(fire:firing G R P peak pass p d old s r F)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy mark flag))
 (type_nf:derives G(nf(obs X)(s 1)V))(price:derives G(fund_body(obs X)(Succ(s 1))(r 3)))
 (operand0:derives G(original_operand X w E x(o 0)(o 12)(s 3)(s 5)))
 (history:purchase G X w N E x Ty o(box p)(s 1)V)
 (cash:at_prices G X Z N E x Ty o s r D V peak pass d goal):derives G goal.
Proof.
 destruct fire as [call edges children frame].
 pose(scene0:=Firing G R P peak pass p d old s r F call edges children frame).
 eapply(at_declaration G X Z P0 w Q U D V T oh th p N E k c depth uf l fn x Ty o R P(ctrl(dst peak)pass)d old s r F Copy mark flag goal
  gr loc caller chosen start stop path root initial call edges children frame cp type_nf price).
 intros J f C ca cb m classifier signed formation physical.
 pose(vis:=later G R P peak pass p d old s r F J f m scene0).
 assert(arg:derives J(original_operand(rx f X)(rr f w)(rn f E)(rn f x)(rn f(o 0))(rn f(o 12))(rn f(s 3))(rn f(s 5)))).
 {pose proof(m _ operand0)as input;unfold original_operand,ArithmeticDevelopedRootOperand.input in input;cbn[rename_formula]in input;
   rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticOccurrenceCopyDescent.move_ren in input;exact input. }
 eapply(history J f(rn f(s 2))(rn f(s 4))(rn f(s 3))(rn f(s 5))(rn f(r 9))(rn f mark)(rr f(coordinates s r))C(rename_formula f goal)m arg physical classifier).
 intros H g dom cod more data.
   eapply(at_trace H(rx g(rx f X))(rn g(rn f Z))R P R1 inside(rn g(rn f peak))(act g(act f pass))(rr g(rr f p))(rn g(rn f d))old(rr g(rr f s))(rr g(rr f r))
   (ArithmeticOffsetSubstitutionSetup.rename_parameters g(ArithmeticOffsetSubstitutionSetup.rename_parameters f F))(rn g(rn f D))(rn g C)(rn g ca)(rn g(rn f(o 3)))(rn g cb)(rn g(rn f(o 5)))
   (rn g(rn f(w 3)))(rn g(rn f(w 4)))(rn g(rn f(w 5)))dom cod(rn g(rn f(s 3)))(rn g(rn f(o 7)))(rename_formula g(rename_formula f goal))alg algorithm).
   + exact(later _ _ _ _ _ _ _ _ _ _ _ H g more vis).
   + exact(symmetry _ _ _ (more _ (m _ root))).
   + exact(signed_up _ _ _ _ _ _ _ _ _ _ _ more signed).
   + exact(formed_up _ _ _ _ _ _ _ _ _ _ _ _ _ more formation).
   + exact(cash J f C ca cb m classifier signed formation H g dom cod more data).
Qed.

(** Use the two original offset paths to recover the copied operand and the
    caller product trace at the depth of this recorded firing. *)
Theorem at_source G X Z P0 w Q U D V T oh th p N E k c depth uf l fn x Ty o
 R P R1 (inside:included seed R1) peak pass d old s r F Copy mark flag goal
 (gr:derives G(grant X Z P0 w Q U D V T oh th))(loc:derives G(anchor X P0 w N E k c depth uf))
 (caller:derives G(original X N E fn x Ty o))(chosen:derives G(pick(box0 w)c fn))
 (start:bounds G p depth uf l)(stop:bounds G p(s 1)(s 2)(s 4))
 (path:derives G(hist p(key depth uf l)(key(s 1)(s 2)(s 4))))
 (root:derives G(Eq(s 1)(w 3)))(initial:derives G(Eq l(w 6)))
 (alg:ArithmeticUniformSweepProvenance.rules(clocked R P))(algorithm:rules R1)(fire:firing G R P peak pass p d old s r F)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy mark flag))
 (type_nf:derives G(nf(obs X)(w 3)V))
 (budget:derives G(ArithmeticDevelopedComponentChecker.price(obs X)(ArithmeticUniformStampObservers.rank_size p)))
 (level:derives G(ArithmeticDevelopedSourcePolicy.depth w))(cut:derives G(Le(Succ c)N))
 (formation:derives G(ArithmeticDevelopedCallerFormation.result(obs X)N E x(o 1)(o 6)(o 7)Ty(o 5)))
 (restore:ArithmeticDevelopedRestoredRead.recovery G(w 3)(w 5)(w 4)V(o 0)(o 1))
 (ux br:term)(copied:derives G(ArithmeticOccurrenceCopyDescent.move(box0 w)c uf(w 6)x(o 12)ux br))
 (arg_start:bounds G p depth ux br)(arg_stop:bounds G p(s 1)(s 3)(s 5))
 (arg_path:derives G(hist p(key depth ux br)(key(s 1)(s 3)(s 5))))
 (cash:at_prices G X Z N E x Ty o s r D V peak pass d goal):derives G goal.
Proof.
 destruct fire as [call edges children frame].
 pose(site0:=Firing G R P peak pass p d old s r F call edges children frame).
 pose(line:=fun a:nat=>nth a[N;E;k;c;depth;uf]Zero).
 assert(cfg:derives G(conditions(obs X)))by(field gr).
 assert(fund:derives G(ArithmeticFusedSelectedPathStart.funded X P0 w))by(field gr).
 pose(back:=ArithmeticDevelopedRootCallee.returned G X P0 w N E k c depth uf l p(s 1)(s 2)(s 4)(and_left _ _ _ fund)loc root start stop path).
 pose(address:=ArithmeticDevelopedRootReadReturn.address G X P0 w line loc(and_left _ _ _ back)level).
 assert(bound:derives G(Le(w 4)(w 3))).
 {apply ArithmeticDiscreteOrder.reflects;eapply right_equality;[exact(and_right _ _ _ address)|eapply left_equality;[apply successor;exact(and_left _ _ _ address)|exact cut]]. }
 pose(arg:=ArithmeticDevelopedRootOperand.at_prefix G X P0 w p line fn x Ty o ux br(s 1)(s 3)(s 5)cfg(and_left _ _ _ fund)loc root caller copied arg_start arg_stop arg_path).
 pose(q:=ctrl(dst peak)pass).
 pose(store:=ArithmeticLiftedPassInvariant.graphs G(core R P)p q(ArithmeticUniformSweepSite.enabled call)).
 pose(tables:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store))).
 pose(fr:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 call))).
 pose(origin:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant G X Z P0 w Q U D V T oh th gr)).
 assert(md:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field gr).
 pose(buy:=ArithmeticDevelopedRootProductSite.from_source G X w N E fn x Ty o(box p)(s 1)D V cfg root(and_right _ _ _ address)bound
  origin caller formation(and_right _ _ _ (and_right _ _ _ md))restore tables(ArithmeticDevelopedRegisteredBeta.raw_table G p q store fr)).
 pose(kids:=ArithmeticLiftedPassEdges.children G(core R P)p d(app old)s _ _ _ _ _ _ children).
 pose(fixed:=fixed_operator G X Z P0 w Q U D V T oh th p N E k c depth uf l(s 1)(s 2)(s 4)(r 2)(r 3)(r 4)
  gr loc start stop path root initial tables(and_left _ _ _ kids)).
 eapply(at_firing G X Z P0 w Q U D V T oh th p N E k c depth uf l fn x Ty o R P R1 inside peak pass d old s r F Copy mark flag goal
  gr loc caller chosen start stop path root initial alg algorithm site0 cp).
 - pose(depth0:=symmetry _ _ _ root);carry type_nf.
 - exact(ArithmeticDevelopedBodyBudget.at_lambda G(obs X)(ArithmeticUniformStampObservers.rank_size p)(s 1)(s 2)(r 2)(r 3)
   (fst(fst stop))(snd(fst stop))(symmetry _ _ _ (and_left _ _ _ fixed))budget).
 - exact arg.
 - exact buy.
 - exact cash.
Qed.
End ArithmeticDevelopedSignedOperandReturn.
Print Assumptions ArithmeticDevelopedSignedOperandReturn.at_recorded.
Print Assumptions ArithmeticDevelopedSignedOperandReturn.at_declaration.
Print Assumptions ArithmeticDevelopedSignedOperandReturn.spend.
Print Assumptions ArithmeticDevelopedSignedOperandReturn.at_trace.
Print Assumptions ArithmeticDevelopedSignedOperandReturn.at_firing.
Print Assumptions ArithmeticDevelopedSignedOperandReturn.at_source.
