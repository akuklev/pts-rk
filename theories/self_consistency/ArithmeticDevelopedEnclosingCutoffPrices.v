(** Cutoff one returns the earlier right operand. Identify its original classifier
    in the two source application rows before pricing the actual launch. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import
 ArithmeticAdditionCancellation ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCapturedBinderRows
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticClauseFormula
 ArithmeticDevelopedCallerReturnFormation ArithmeticDevelopedCertifiedShift
 ArithmeticDevelopedCompactPackage ArithmeticDevelopedDeclarationPolicy
 ArithmeticDevelopedDeclaredComponentGrades ArithmeticDevelopedDomainGap
 ArithmeticDevelopedEnclosingBodyOrigin ArithmeticDevelopedEnclosingBodyQuery
 ArithmeticDevelopedEnclosingCalleeEdge ArithmeticDevelopedEnclosingCallerChildren
 ArithmeticDevelopedEnclosingCutoffLift ArithmeticDevelopedEnclosingCutoffReturn
 ArithmeticDevelopedEnclosingSweptRank ArithmeticDevelopedPhysicalCopyRules
 ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedPhysicalStructuralRules
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRegisteredDomain
 ArithmeticDevelopedRegisteredTyping ArithmeticDevelopedReturnPrices ArithmeticDevelopedRootCallee
 ArithmeticDevelopedSelectedClassifierSquare ArithmeticDevelopedSelectedQueryReturn
 ArithmeticDevelopedSignedMarkedPass ArithmeticDevelopedSourceChecks ArithmeticDevelopedSweepPriceQuery
 ArithmeticDigitBounds ArithmeticDomainSyntax ArithmeticEquality ArithmeticFactTransport
 ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopySweepChain
 ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOperandScene ArithmeticFusedOperandStamp
 ArithmeticFusedPathDeclarationNestedReturn ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedRetainedLambda ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedQueryLambda
 ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedSpineSyntax
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable
 ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedSymbolicSweepErasure ArithmeticFusedZeroHead ArithmeticFusedZeroSelection
 ArithmeticGreedyClassifierGrades ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticInductionSyntax ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassCases
 ArithmeticLiftedPassProgram ArithmeticLogicalDeductions ArithmeticLookupViews ArithmeticNormalCallBounds
 ArithmeticNormalReadIdentity ArithmeticNormalShift ArithmeticNormalizedApplicationOrigin
 ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteAlternatives
 ArithmeticOffsetSubstitutionSetup ArithmeticOrderDeductions ArithmeticOriginalApplicationOccurrences
 ArithmeticParallelPassNodeAgreement ArithmeticProjectedNormalInputs ArithmeticProjectedRawInput
 ArithmeticQuantifierBlocks ArithmeticRankStampVariableGrade ArithmeticRankedLookupInterfaces
 ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexCases ArithmeticRankedRedexProgram
 ArithmeticScopeViews ArithmeticSelectedStampWitness ArithmeticSelectedVariableClassifier
 ArithmeticShiftCancellation ArithmeticShiftEnvelopes ArithmeticShiftFunctionality
 ArithmeticShiftOutputScope ArithmeticShiftTotality ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticStampCopyProgram ArithmeticSuccessorDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTreeCodes ArithmeticTreeDeductions
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypedSourcePackets
 ArithmeticTypedSourceTransfer ArithmeticTypingFunctionality ArithmeticTypingOffsetParameters
 ArithmeticUniformLambdaView ArithmeticUniformRankedNodes ArithmeticUniformSweep
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepInduction ArithmeticUniformSweepSite
 EAProofTactics ElementaryArithmetic ElementaryArithmeticSyntax StructuralCodes.
Module ArithmeticDevelopedEnclosingCutoffPrices.

Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation fs:=(nat->term). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation ctx:=(binary GExtend).
Local Abbreviation fixed:=ArithmeticUniformSweepInduction.fixed. Local Abbreviation family:=ArithmeticUniformSweepInduction.pass.
Local Abbreviation mon:=ArithmeticDevelopedPhysicalQueryMotive.monitor. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation prefix A e t:=(ArithmeticInductionSyntax.before(ArithmeticRankedOccurrenceInduction.property(ArithmeticUniformSweepInduction.motive A)e)t).
Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env. Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ad:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid. Local Abbreviation parts:=ArithmeticLiftedPassCases.observations. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation hit:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Definition box (b:fs):=(ArithmeticOccurrenceCopyCarrier.fields(b 3)(b 2)(b 5)(b 4)).
Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation source:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation retained:=ArithmeticDevelopedEnclosingBodyOrigin.retained. Local Abbreviation form:=ArithmeticRankedLookupInterfaces.grades.
  Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation bank:=ArithmeticTypedSourceTransfer.models.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rm:=rename_parameters. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation shape:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation wk:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Ltac later m src:=let h:=fresh in pose proof(m _ src)as h;
 rewrite ?ArithmeticFusedSelectedTypedMark.row_ren,?ArithmeticFusedSelectedTypedMarkTable.model_ren,
 ?conditions_rename,?ArithmeticTypedSourceTransfer.includes_rename,?ArithmeticTypedSourceTransfer.models_rename,?ArithmeticRankedLookupInterfaces.grades_ren,
 ?ArithmeticHereditaryNormalSyntax.normal_rename,?ArithmeticTypedEnvironmentSyntax.typing_rename,
 ?ArithmeticOccurrenceCopyDescent.models_ren,?ArithmeticFusedOccurrenceCopyChoice.picked_ren,
 ?ArithmeticFusedOperandStamp.row_ren,?ArithmeticFusedOperandScene.scene_ren,?ArithmeticFusedOccurrenceCopyHead.shape_ren,
 ?ArithmeticDevelopedCompactPackage.funded_ren,?ArithmeticDevelopedCertifiedShift.witness_ren,?ArithmeticFusedOccurrenceCopySweepCode.keeps_ren,
 ?ArithmeticDevelopedSweepPriceQuery.query_ren,?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticCallSyntax.pair_rename in h;exact h.

Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation size:=ArithmeticDevelopedCertifiedShift.size.
Local Ltac carry m h:=let z:=fresh in pose proof(m _ h)as z;rewrite ?ArithmeticCheckerFacts.model_rename,?ArithmeticCheckerFacts.fact_rename,
 ?ArithmeticHereditaryNormalSyntax.normal_rename,?ArithmeticNormalizedApplicationOrigin.parts_ren,?ArithmeticCapturedBinderRows.row_ren,?ArithmeticTypedSourcePackets.read_rename,
 ?ArithmeticDevelopedCertifiedShift.witness_ren,?ArithmeticTypedSourceTransfer.models_rename,?conditions_rename,
 ?ArithmeticOriginalApplicationOccurrences.origin_ren,?ArithmeticTypedEnvironmentSyntax.typing_rename,?ArithmeticBinaryConstructors.binary_rename in z;first[exact z|cbn[map rename_term] in z;repeat rewrite rename_term_comp in z;repeat rewrite rename_term_comp;exact z].

Local Lemma changed G k a b u v (wa:derives G(wk k a u))(ea:derives G(Eq a b))(eu:derives G(Eq u v)):derives G(wk k b v).
Proof.
 eapply ArithmeticDevelopedCertifiedShift.open_witness;[exact wa|];intros J f R m steps;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
 eapply ArithmeticDevelopedCertifiedShift.record;[exact(and_left _ _ _ steps)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ steps)];repeat first[split|exact tt|apply eq_reflexivity|exact(m _ ea)|exact(m _ eu)]].
Qed.

(** Generate the missing side of a weakening square on a scoped term. *)
Local Lemma lift_at G n k t goal (scope:sc G n t)(bound:derives G(Le k n))
 (use:forall J f u,ext G J f->derives J(wk(rn f k)(rn f t)u)->sc J(Succ(rn f n))u->derives J(rename_formula f goal)):derives G goal.
Proof.
 destruct scope as [B [R [mr scoped]]]. pose(W:=ArithmeticShiftEnvelopes.limit B).
 eapply(ArithmeticProjectedRawInput.fresh G W _);intros J f T m mw.
 assert(fit:derives J(Le(ArithmeticShiftEnvelopes.limit(rn f B))(rn f W)))by(unfold W;rewrite ArithmeticShiftEnvelopes.limit_rename;apply reflexive).
 pose(cert:=ArithmeticShiftTotality.shift_total J(rn f B)(rn f R)(rn f W)T(rn f n)(rn f k)(rn f t)ltac:(carry m mr)mw fit(m _ bound)ltac:(carry m scoped)).
 eapply ex_elim;[exact cert|].
 match goal with |- derives (?hd::?L) _=>pose(m1:=ArithmeticSourceModelWitnesses.under_binder J hd);pose(K:=hd::L);pose(h:=here L hd)end.
 pose(g:=Datatypes.S). pose(fg:=fun x=>g(f x)). pose(m2:=join _ _ _ _ _ m m1).
 pose(proof:=and_right _ _ _ (and_right _ _ _ h)).
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(use K fg(Var 0)m2).
 - eapply(ArithmeticDevelopedCertifiedShift.record K (rn g(rn f W))(rn g T));[carry m1 mw|].
   unfold fg;rewrite <-(rename_term_comp k g f),<-(rename_term_comp t g f);exact proof.
 - exists(rn g(rn f W)),(rn g T);split;[carry m1 mw|].
   unfold fg;rewrite <-(rename_term_comp n g f).
   eapply(ArithmeticShiftOutputScope.output_scope K(rn g(rn f B))(rn g(rn f R))(rn g(rn f W))(rn g T)(rn g(rn f n))(rn g(rn f k))(rn g(rn f t))(Var 0)).
   + pose proof(m _ mr)as h0;rewrite ArithmeticCheckerFacts.model_rename in h0;carry m1 h0.
   + carry m1 mw.
   + pose proof(m1 _ fit)as h0;cbn[rename_formula]in h0;rewrite ArithmeticShiftEnvelopes.limit_rename in h0;exact h0.
   + exact(m1 _ (m _ bound)).
   + pose proof(m _ scoped)as h0;rewrite ArithmeticCheckerFacts.fact_rename in h0;carry m1 h0.
   + exact proof.
Qed.

Local Lemma sc_later G J f n t (m:ext G J f)(q:sc G n t):sc J(rn f n)(rn f t).
Proof. destruct q as [B [R [md st]]];exists(rn f B),(rn f R);split;[carry m md|carry m st]. Qed.
Local Lemma shift_equal G k t u v (a:derives G(wk k t u))(b:derives G(wk k t v)):derives G(Eq u v).
Proof.
 pose(W:=Add(size k t u)(size k t v)).
 eapply(ArithmeticProjectedRawInput.fresh G W);intros J f R m md;cbn[rename_formula].
 eapply(ArithmeticShiftFunctionality.shift_unique J(rn f W)R(rn f k)(rn f t));[exact md| |];
 eapply ArithmeticDevelopedSelectedClassifierSquare.in_table;[exact md|rewrite <-ArithmeticDevelopedCertifiedShift.size_ren;exact(m _ (ArithmeticAdditionCancellation.extend_right G _ _))|carry m a|exact md|rewrite <-ArithmeticDevelopedCertifiedShift.size_ren;exact(m _ (ArithmeticDigitBounds.extend_left G _ _))|carry m b].
Qed.

(** If the original parent weakens its domain at k, the two successive
    index-one lookup shifts commute with that same weakening. The last
    type is also a shift at index one, so the inner application cancels it. *)
Local Lemma end_square G n mid B (scope:sc G n mid)(placed:derives G(wk Zero mid B)) t
 (body:derives G(wk Zero t mid))(positive:derives G(Le one n)):derives G(wk one mid B).
Proof.
 eapply(lift_at G n one mid _ scope positive);intros J f other m sh _.
 rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
 pose(b:=ArithmeticDevelopedSelectedClassifierSquare.commute J(rn f n)Zero(rn f t)(rn f mid)(rn f mid)other(sc_later _ _ _ _ _ m scope) ltac:(carry m body)ltac:(carry m body)sh).
 pose(id:=shift_equal J Zero(rn f mid)other(rn f B)b ltac:(carry m placed)).
 exact(changed _ _ _ _ _ _ sh(eq_reflexivity _ _)id).
Qed.

Local Lemma lookup_square G n k U W h F V goal
 (idx:derives G(Le k n))(s0:sc G n U)(s1:sc G(Succ n)W)
 (domain:derives G(wk k U W))(first:derives G(wk Zero U h))(second:derives G(wk Zero h F))
 (last:derives G(wk(Succ(Succ k))F V))
 (use:forall J f mid,ext G J f->derives J(wk Zero(rn f W)mid)->derives J(wk one mid(rn f V))->derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply(lift_at G n Zero U _ s0(zero G n));intros J f h0 m start scope.
 pose(id:=shift_equal J Zero(rn f U)(rn f h)h0 ltac:(carry m first)start).
 pose(two:=changed J Zero(rn f h)h0(rn f F)(rn f F)ltac:(carry m second)id(eq_reflexivity _ _)).
 eapply(lift_at J(Succ(rn f n))(Succ(rn f k))h0 _ scope(ArithmeticSuccessorDeductions.successor_monotone _ _ _ (m _ idx))).
 intros K g mid next bridge scoped;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun i=>g(f i));pose(both:=join _ _ _ _ _ m next).
 assert(recast:forall x,rn g(rn f x)=rn fg x)by(intro x;exact(rename_term_comp x g f)).
 pose proof(next _ start)as start1;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!recast in start1.
 pose proof(next _ two)as two1;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,recast in two1.
 change(derives K(wk(Succ(rn g(rn f k)))(rn g h0)mid))in bridge;rewrite recast in bridge.
 pose(l:=ArithmeticDevelopedSelectedClassifierSquare.commute K(Succ(rn fg n))(rn fg k)(rn fg U)(rn fg W)(rn g h0)mid(sc_later _ _ _ _ _ both s1)ltac:(carry both domain)start1 bridge).
 change(sc K(Succ(Succ(rn g(rn f n))))mid)in scoped;rewrite recast in scoped.
 pose(r:=ArithmeticDevelopedSelectedClassifierSquare.commute K(Succ(Succ(rn fg n)))(Succ(rn fg k))(rn g h0)mid(rn fg F)(rn fg V)scoped bridge two1 ltac:(carry both last)).
 eapply(use K fg mid both l);eapply(end_square _ _ _ _ scoped r _ l);apply ArithmeticSuccessorDeductions.successor_monotone,zero.
Qed.

Local Lemma shifted_identity G M Q n t u h v (mm:derives G(bank M))(mq:derives G(bank Q))
 (normal:derives G(nf M n t))(link:derives G(wk Zero t u))
 (read0:derives G(ArithmeticTypedSourcePackets.read Q(Succ n)u h v)):derives G(Eq u v).
Proof.
 pose(cap:=sum[ArithmeticGreedyClassifierGrades.footprint M;ArithmeticGreedyClassifierGrades.footprint Q;size Zero t u;invoke Scope[Succ n;u];ArithmeticNormalCallBounds.both_head(Succ n)u]).
 eapply(ArithmeticSourceModelWitnesses.with_model G cap);intros J f R N T H m _ _ _ _ cfg0.
 pose(P:=ArithmeticTypedModelSyntax.instance(rn f cap)R N T H).
 assert(cash:forall a,derives G(Le a cap)->derives J(Le(rn f a)(rn f cap)))by(intros a h0;exact(m _ h0)).
 pose(im:=ArithmeticRankStampVariableGrade.include_models J(rm f M)(rn f cap)R N T H ltac:(carry m mm)cfg0(cash (ArithmeticGreedyClassifierGrades.footprint M) ltac:(unfold cap;ArithmeticFusedZeroSelection.pick))).
 pose(iq:=ArithmeticRankStampVariableGrade.include_models J(rm f Q)(rn f cap)R N T H ltac:(carry m mq)cfg0(cash (ArithmeticGreedyClassifierGrades.footprint Q) ltac:(unfold cap;ArithmeticFusedZeroSelection.pick))).
 pose(md:=original_model J P cfg0);pose(nm:=normal_model J P cfg0).
 assert(sh:derives J(raw(syntax_table P)(Succ(syntax_bound P))Shift[Zero;rn f t;rn f u])).
 { eapply ArithmeticDevelopedSelectedClassifierSquare.in_table;[exact md| |carry m link].
   change(derives J(Le(size(rn f Zero)(rn f t)(rn f u))(syntax_bound P)));rewrite <-ArithmeticDevelopedCertifiedShift.size_ren.
   eapply transitive;[apply cash;unfold cap;ArithmeticFusedZeroSelection.pick|apply ArithmeticTypedModelSyntax.syntax_cover]. }
 eapply(ArithmeticNormalReadIdentity.readback_identity J true(normal_bound P)(syntax_table P)(Succ(syntax_bound P))(normal_table P)(Succ(rn f n))(rn f u)(rn f h)(rn f v)nm).
 - eapply(ArithmeticNormalShift.normal_shift J true(normal_bound P)(syntax_bound P)(syntax_table P)(normal_table P)(rn f n)Zero(rn f t)(rn f u)md nm);[eapply ArithmeticTypedSourceTransfer.auxiliary;[exact im|carry m normal]|exact sh| |].
   + pose(h0:=cash (invoke Scope[Succ n;u])ltac:(unfold cap;ArithmeticFusedZeroSelection.pick));rewrite ArithmeticCallSyntax.invoke_rename in h0;eapply transitive;[exact h0|apply ArithmeticTypedModelSyntax.syntax_cover].
   + pose(h0:=cash (ArithmeticNormalCallBounds.both_head(Succ n)u)ltac:(unfold cap;ArithmeticFusedZeroSelection.pick));rewrite ArithmeticNormalCallBounds.both_rename in h0;eapply transitive;[exact h0|apply ArithmeticTypedModelSyntax.normal_cover].
 - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact iq|carry m read0].
Qed.
Local Abbreviation rule M n E f x C o:=(ArithmeticNormalizedApplicationOrigin.parts M n E f x C(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(o 6)(o 7)(o 8)).
Local Abbreviation typedread:=ArithmeticTypedSourcePackets.read.
Local Abbreviation subrow:=ArithmeticCapturedBinderRows.row.
Local Abbreviation lookup W R D k T:=(raw R(Succ W)Lookup[D;k;T]).

Local Lemma lookup_fields G W R D U a F goal (md:derives G(model W R(Succ W)))
 (found:derives G(lookup W R(ctx(ctx D U)a)one F))
 (use:forall J f h,ext G J f->derives J(wk Zero(rn f U)h)->derives J(wk Zero h(rn f F))->derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(cases:=ArithmeticLookupViews.lookup_view G W R(ctx D U)a one F md found).
 eapply or_elim;[exact cases|apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|eapply and_left;apply here]|].
 match goal with |- derives (?H::?L) _=>eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(here L H)] end.
 unfold ArithmeticQuantifierBlocks.raise.
 match goal with |- derives (?H::?L) _=>pose(f:=fun i=>2+i);pose(info:=here L H);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 (ArithmeticLookupViews.successor_view W R(ctx D U)one F::G) W H);pose(J:=H::L) end.
 pose(more:=fun P(z:derives G P)=>m P(under _ _ _ z)).
 assert(md1:derives J(model(rn f W)(rn f R)(Succ(rn f W))))by(carry more md).
 pose(ix:=imp_elim _ _ _ (arithmetic _ _ (successor_injective _ _))(and_left _ _ _ info)).
 pose proof(and_left _ _ _ (and_right _ _ _ info))as child;unfold ArithmeticClauseFormula.up in child;rewrite ArithmeticBinaryConstructors.binary_rename in child.
 assert(at_zero:derives J(lookup(rn f W)(rn f R)(ctx(rn f D)(rn f U))Zero(Var 1)))by(eapply ArithmeticFactTransport.transport;[|exact child];eqs).
 pose(first:=ArithmeticSelectedVariableClassifier.zero_shift _ _ _ _ _ _ md1 at_zero).
 pose proof(and_right _ _ _ (and_right _ _ _ info))as second;unfold ArithmeticClauseFormula.up in second.
 eapply(use _ f(Var 1)more);eapply ArithmeticDevelopedCertifiedShift.record;[exact md1|exact first|exact md1|exact second].
Qed.

Local Lemma codomain_read G Q M n x C raw0 script L H A V W mid (mq:derives G(conditions Q))(mm:derives G(bank M))
 (normal:derives G(nf M n W))(head:derives G(Eq C(pi A V)))(rows:derives G(subrow Q n Zero x C raw0 script(pi L H)))
 (first:derives G(wk Zero W mid))(last:derives G(wk one mid V)):derives G(wk Zero W H).
Proof.
 eapply(ArithmeticCapturedBinderRows.project G Q false n Zero x C A V raw0 script(pi L H)_ mq head rows).
 intros J f lifted ar br dh dk U H1 m _ endpoint _ _ _ body;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
 pose(cfg1:=ltac:(carry m mq):derives J(conditions(rm f Q))).
 pose(cancel:=ArithmeticDevelopedCertifiedShift.cancel J one(rn f mid)(rn f V)(syntax_bound(rm f Q))(syntax_table(rm f Q))lifted br ltac:(carry m last)(original_model _ _ cfg1)(and_left _ _ _ body)).
 assert(rd:derives J(typedread(rm f Q)(Succ(rn f n))(rn f mid)dk H1))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ body)];eqs).
 pose(agree:=shifted_identity J(rm f M)(rm f Q)(rn f n)(rn f W)(rn f mid)dk H1 ltac:(carry m mm)(ArithmeticTypedSourceTransfer.joint _ _ cfg1)ltac:(carry m normal)ltac:(carry m first)rd).
 rewrite ArithmeticBinaryConstructors.binary_rename in endpoint.
 pose(he:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ endpoint).
 eapply changed;[carry m first|apply eq_reflexivity|exact(transitivity _ _ _ _ agree(symmetry _ _ _ he))].
Qed.

(** The source application ((fn x) sibling) has the classifier of x.
    Both codomain substitutions and their ReadN endpoints come from its two
    recorded application rules. *)
Theorem original_classifier G X M Y n k E D fn x sibling C T (o outer:fs) U a F box0 c
 (Q:=source X)(W:=o 0)
 (mq:derives G(conditions Q))(mm:derives G(bank M))(my:derives G(conditions Y))
 (inner:derives G(orig X(Succ n)E fn x C o))(parent:derives G(rule Q(Succ n)E(app fn x)sibling T outer))
 (cut:derives G(Le k n))(normU:derives G(nf M n U))(normW:derives G(nf M(Succ n)W))
 (whole:derives G(wk k(pi U(pi a F))(pi W(o 1))))
 (machine:derives G(cm box0))(sel:derives G(hit box0 one c))(typed:derives G(ty Y(Succ(Succ n))(ctx(ctx D U)a)c F)):derives G(Eq T W).
Proof.
 pose(innerRule:=and_left _ _ _ (and_right _ _ _ inner)).
 assert(typedInner:derives G(ty Q(Succ n)E(app fn x)C))by field(and_left _ _ _ inner).
 pose(eqC:=ArithmeticTypingFunctionality.type_unique G _ _ _ _ (Succ n)E(app fn x)C(pi(outer 0)(outer 1))(original_model _ _ mq)(normal_model _ _ mq)typedInner(and_left _ _ _ parent)).
 assert(nested:derives G(subrow Q(Succ n)Zero x(o 1)(o 6)(o 7)(pi(outer 0)(outer 1)))).
 { apply and_intro;[field innerRule|].
   assert(rd0:derives G(typedread Q(Succ n)(o 6)(o 7)C))by field innerRule.
   eapply ArithmeticFactTransport.transport;[|exact rd0];eqs. }
 (* The index-one lookup shifts the same classifier across both binders. *)
 pose(look:=and_right _ _ _ (ArithmeticFusedSelectedQueryLambda.at_variable G Y box0 _ _ one c F my machine sel typed)).
 pose(sh:=ArithmeticDevelopedDomainGap.identify _ _ _ _ _ _ _ _ whole(eq_reflexivity _ _)(eq_reflexivity _ _)).
 assert(bodyW:derives G(wk Zero W(outer 1))).
 { eapply(ArithmeticDevelopedCallerReturnFormation.shifted_product G(Succ k)a F(o 1)_ (and_right _ _ _ sh));intros J f ann V m lit _ last;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
   pose(lookup1:=m _ look);rewrite ArithmeticCheckerFacts.fact_rename in lookup1;cbn[map]in lookup1;rewrite !ArithmeticBinaryConstructors.binary_rename in lookup1.
   eapply(lookup_fields J _ _ (rn f D)(rn f U)(rn f a)(rn f F)_ ltac:(carry m (original_model _ _ my)) lookup1).
   intros K g h move left right;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
   pose(fg:=fun i=>g(f i));pose(both:=join _ _ _ _ _ m move).
   repeat rewrite rename_term_comp in *.
   eapply(ArithmeticProjectedNormalInputs.with_inputs K(rm fg M)(rm fg M)(rn fg n)(rn fg U)(rn fg W)_ ltac:(carry both mm)ltac:(carry both mm)ltac:(carry both normW)ltac:(carry both normU)).
   intros L j next s0 s1;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
   pose(fgj:=fun i=>j(fg i));pose(allm:=join _ _ _ _ _ both next).
   pose(global:=join _ _ _ _ _ move next).
   change(sc L(Succ(rn j(rn fg n)))(rn j(rn fg W)))in s1.
   rewrite !rename_term_comp in s0,s1|-*.
   assert(left0:derives L(wk Zero(rn fgj U)(rn j h)))by(carry next left).
   assert(right0:derives L(wk Zero(rn j h)(rn fgj F)))by(carry next right).
   eapply(lookup_square L(rn fgj n)(rn fgj k)(rn fgj U)(rn fgj W)(rn j h)(rn fgj F)(rn j(rn g V))_ (allm _ cut)s0 s1 ltac:(carry allm (and_left _ _ _ sh))left0 right0 ltac:(carry global last)).
   intros H2 z mid m0 first last0;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
   pose(fall:=fun i=>z(fgj i));pose(all:=join _ _ _ _ _ allm m0).
   repeat rewrite rename_term_comp in *.
   eapply(codomain_read H2(rm fall Q)(rm fall M)(Succ(rn fall n))(rn fall x)(rn fall(o 1))(rn fall(o 6))(rn fall(o 7))(rn fall(outer 0))(rn fall(outer 1))(rn z(rn j(rn g ann)))(rn z(rn j(rn g V)))(rn fall W)mid ltac:(carry all mq)ltac:(carry all mm)ltac:(carry all normW)).
   - pose proof(m0 _ (next _ (move _ lit)))as l0;cbn[rename_formula]in l0;repeat rewrite ArithmeticBinaryConstructors.binary_rename in l0;repeat rewrite rename_term_comp in l0;repeat rewrite rename_term_comp;exact l0.
   - carry all nested.
   - exact first.
   - repeat rewrite rename_term_comp;exact last0. }
 pose(data:=parent).
 assert(subst0:derives G(raw(syntax_table Q)(Succ(syntax_bound Q))Substitute[Zero;sibling;outer 1;outer 6]))by field data.
 pose(same:=ArithmeticDevelopedCertifiedShift.cancel G Zero W(outer 1)(syntax_bound Q)(syntax_table Q)sibling(outer 6)bodyW(original_model _ _ mq)subst0).
 assert(rd:derives G(typedread Q(Succ n)(outer 6)(outer 7)T))by field data.
 assert(actual:derives G(typedread Q(Succ n)W(outer 7)T))by(eapply ArithmeticFactTransport.transport;[|exact rd];eqs).

 apply symmetry;eapply(ArithmeticDevelopedSelectedQueryReturn.classifier_identity G Q(Succ n)E x W(outer 7)T mq);[field(and_left _ _ _ (and_right _ _ _ inner))|exact actual].
Qed.
Local Lemma peel G X Z n D A t T l goal
 (table:derives G(chart X Z))(typed:derives G(node X Z n D(lam A t)T l))
 (use:forall J f W b,ext G J f->derives J(Eq(rn f T)(pi(rn f A)W))->
   derives J(node(rx f X)(rn f Z)(Succ(rn f n))(ctx(rn f D)(rn f A))(rn f t)W b)->
   derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.invert G X Z n D(lam A t)T l goal table typed).
 intros J f rule s more dep env raw ty lab hdr kids;rewrite ArithmeticBinaryConstructors.binary_rename in raw.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact raw];discriminate].
 pose(aa:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ raw);pose(cc:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ raw).
 pose(C:=ArithmeticBinaryConstructors.binary_equal J GExtend _ _ _ _ env aa);pose(n1:=successor _ _ _ dep).
 apply(use J f(s 4)(s 8)more).
 - eapply transitivity;[exact(transitivity _ _ _ _ ty(and_left _ _ _ (and_right _ _ _ hdr)))|].
   apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact aa|apply eq_reflexivity].
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ kids)];eqs.
Qed.

Local Lemma at_binders G X Z M n k E D fn x sib C T (o outer:fs) U a c V label box0
 (Q:=source X)(W:=o 0)
 (cfg0:derives G(conditions Q))(md:derives G(conditions M))(chart0:derives G(chart X Z))
 (signed:derives G(node X Z n D(lam U(lam a c))V label))
 (inner:derives G(orig X(Succ n)E fn x C o))(parent:derives G(rule Q(Succ n)E(app fn x)sib T outer))
 (cut:derives G(Le k n))(normV:derives G(nf M n V))(normW:derives G(nf M(Succ n)W))
 (whole:derives G(wk k V(pi W(o 1))))(machine:derives G(cm box0))(sel:derives G(hit box0 one c)):derives G(Eq T W).
Proof.
 eapply(peel G X Z n D U(lam a c)V label _ chart0 signed);intros J f C1 label1 m outerType signed1.
 rewrite ArithmeticBinaryConstructors.binary_rename in signed1.
 eapply(peel J(rx f X)(rn f Z)(Succ(rn f n))(ctx(rn f D)(rn f U))(rn f a)(rn f c)C1 label1 _ ltac:(later m chart0)signed1).
 intros K g F label2 next innerType child. cbn[rename_formula];rewrite !rename_term_comp.
 pose(fg:=fun i=>g(f i));pose(both:=join _ _ _ _ _ m next).
 pose proof(next _ outerType)as upper;cbn[rename_formula]in upper;rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in upper.
 rewrite rename_term_comp in innerType.
 pose(id:=transitivity _ _ _ _ upper(ArithmeticBinaryConstructors.binary_equal K TPi _ _ _ _ (eq_reflexivity K(rn fg U))innerType)).
 pose proof(both _ normV)as nv;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nv.
 assert(full:derives K(nf(rm fg M)(rn fg n)(pi(rn fg U)(pi(rn fg a)F))))by(eapply ArithmeticFactTransport.transport;[|exact nv];eqs).
 pose(children:=ArithmeticFusedZeroHead.children K(rm fg M) ArithmeticBinaryConstructors.PiNode(rn fg n)(rn fg U)(pi(rn fg a)F)ltac:(carry both md)full).
 rewrite ArithmeticSelectedStampWitness.ren_comp,ArithmeticBinaryConstructors.binary_rename in child;cbn[rename_term]in child;repeat rewrite rename_term_comp in child.
 eapply(original_classifier K(rx fg X)(rm fg M)(source(rx fg X))(rn fg n)(rn fg k)(rn fg E)(rn fg D)(rn fg fn)(rn fg x)(rn fg sib)(rn fg C)(rn fg T)(rr fg o)(rr fg outer)(rn fg U)(rn fg a)F(rr fg box0)(rn fg c) ltac:(carry both cfg0)(ArithmeticTypedSourceTransfer.joint K _ ltac:(carry both md))ltac:(carry both cfg0)ltac:(carry both inner)ltac:(carry both parent)(both _ cut)(and_left _ _ _ children)ltac:(carry both normW)).
 - eapply changed;[carry both whole|exact id|apply eq_reflexivity].
 - later both machine.
 - later both sel.
 - eapply ArithmeticDevelopedRegisteredTyping.at_node;[later both chart0|exact child].
Qed.

(** The literal endpoint of this enclosing frame is the earlier right
    operand itself: the selected body is its zero-shift and the frame
    substitutes at precisely zero. *)
Lemma returned_operand G (b v r:fs) hd fee a c up al bl p kind s d layout
 (machine:derives G(valid b))
 (packet:derives G(retained b(v 8)(v 10)(v 11)(v 17)(r 2)(r 3)hd fee(r 10)(r 11)a c up al bl))
 (sel:derives G(hit(box b)one c))(frame:ArithmeticUniformSweepBetaSource.frame G p kind s d r layout):
 derives G(Eq(r 9)(v 8)).
Proof.
 pose(same:=and_left _ _ _ (ArithmeticDevelopedEnclosingCutoffLift.selected_image G b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ machine packet sel)).
 pose(ctr:=ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ frame).
 eapply(ArithmeticShiftCancellation.cross_model G(b 3)(b 2)(r 0)(r 1)Zero(r 6)(v 8)up(r 9));[exact(and_left _ _ _ (and_right _ _ _ machine))|exact(ArithmeticUniformSweepBetaSource.operation_model _ _ _ _ _ _ _ frame)|exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ packet)))|].
 eapply ArithmeticFactTransport.transport;[|exact ctr];eqs.
Qed.
(** Compare the stored signed pair against a physical lambda view at its actual cost. *)
Local Lemma at_view G p d n t l g i j A B al bl ag bg dom ah bh
 (mq:derives G(ArithmeticRankedRedexCases.model_at(pars p)))
 (asked:derives G(read(pars p)n t l i j))(head:derives G(Eq t(lam A B)))
 (fields:derives G(ArithmeticUniformLambdaView.parts p d n A B l g al bl ag bg dom ah bh)):
 derives G(And(Eq dom i)(Eq bg j)).
Proof.
 pose(v:=fun k=>nth k[A;B;g;al;bl;d;bh]Zero).
 pose(q:=pars p).
 assert(current:derives G(ArithmeticFusedOccurrenceCopySweepCode.side(q 0)(q 1)n t l dom bg v 0)).
 { apply and_intro;[exact head|apply and_intro;[exact(and_left _ _ _ fields)|]].
   exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ fields)))). }
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true q t l n i j);[exact asked|].
 intros K k u more fit seen.
 pose proof(more _ current)as side0;rewrite ArithmeticFusedOccurrenceCopySweepChain.side_ren in side0.
 pose(bank:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more mq).
 pose(agree:=ArithmeticFusedOccurrenceCopySweepChain.same_entry K(rr k q)(rr k q)(rn k n)(rn k n)(rn k t)(rn k l)(rn k i)(rn k j)(rn k dom)(rn k bg)u 0(rr k v)0 bank bank seen side0).
 apply and_intro;apply symmetry;[exact(and_left _ _ _ agree)|exact(and_right _ _ _ agree)].
Qed.
Local Lemma from_read G p d n t l g i j
 (machine:derives G(ArithmeticRankedRedexCases.model_at(pars p)))
 (actual:derives G(read(pars p)n t l i j)):
 ArithmeticDevelopedReturnPrices.prices G p d n t l g i j.
Proof.
 intros J f A B al bl ag bg dom ah bh m head fields.
 eapply(at_view J(rr f p)(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f i)(rn f j)A B al bl ag bg dom ah bh).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ m machine).
 - pose proof(m _ actual)as h;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren in h;exact h.
 - exact head.
 - exact fields.
Qed.
Theorem at_typed_return G Q Pol X0 Z0 P0 (w0:fs) K0 Y0 addr0 D0 e kind (s r v b o:fs)
 I U V C oh th F T R budget room ctrl layout copy mark flag fn x result uf lf ux mx
 a c up al bl A B g Yreq da i db j
 (p:=fixed e)(q:=family e)(d:=e 4)(sigma:=env p)(n:=v 0)
 (Z:=subst_term sigma Z0)(X:=sx sigma X0)(P:=ArithmeticOffsetSubstitutionSetup.subst_parameters sigma P0)(w:=ss sigma w0)
 (K:=subst_parameters sigma K0)(Y:=subst_parameters sigma Y0)(D:=subst_term sigma D0)(base:=ss sigma addr0)(addr:=ad n base)(E:=addr 1)
 (motive:=mon(clocked Q Pol)X0 Z0 P0 w0 K0 Y0 addr0 D0(w0 3)(w0 4)(w0 5))
 (wanted_type:=pi(v 7)(pi a(pi A B)))(hd:=s 6)(fee:=r 14)
 (event:ArithmeticDevelopedPhysicalCopyRules.firing G X Z P w K Y base D I U V C oh th F T R budget room ctrl p q d kind s r layout copy mark flag Q Pol)
 (aligned:ArithmeticUniformSweep.aligned e)(ih:derives G(prefix motive e(app(s 2)(s 3))))
 (machine:derives G(valid b))(step:derives G(parts b beta v))(dep:derives G(Eq n(s 1)))
 (place:derives G(Eq(app(v 1)(v 2))(s 2)))(lab:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))
 (original:derives G(orig X(Succ n)E fn x result o))
 (left:derives G(reg X Z P w addr fn(o 10)uf lf(pi(o 0)(o 1))(o 9)(o 11)))(lt:track G p(addr 4)uf lf n(v 1)(v 3))
 (chosen:derives G(hit(ArithmeticFusedSelectedQuerySource.box w)(addr 3)fn))
 (right:derives G(reg X Z P w addr x(o 12)ux mx(o 0)(o 3)(o 13)))(rt:track G p(addr 4)ux mx n(v 2)(v 4))
 (paid_op:derives G(ArithmeticDevelopedEnclosingSweptRank.operator_fields p v g))
 (packet:derives G(retained b(v 8)(v 10)(v 11)(v 17)(r 2)(r 3)hd fee(r 10)(r 11)a c up al bl))
 (selected:derives G(hit(box b)(Succ Zero)c))
 (observer:derives G(bank Yreq))(request:derives G(form Yreq(Succ(Succ n))(ctx(ctx D(v 7))a)A B da i db j))
 (function_body:derives G(shape(r 3)))
 (judgment:derives G(ty Yreq(Succ(Succ n))(ctx(ctx D(v 7))a)c(pi A B))):
 ArithmeticDevelopedReturnPrices.prices G p d(s 1)(r 9)mark(s 10)i j.
Proof.
 pose(actual:=ArithmeticDevelopedEnclosingCutoffReturn.at_typed_site G Q Pol X0 Z0 P0 w0 K0 Y0 addr0 D0 e kind s r v b o I U V C oh th F T R budget room ctrl layout copy mark flag fn x result uf lf ux mx
   a c up al bl A B g Yreq da i db j event aligned ih machine step dep place lab original left lt chosen right rt paid_op packet selected observer request function_body judgment).
 destruct event as [grant level money lower outer edges sons fr alg cp post lhs rhs].
 apply from_read;[exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 outer))))|exact(and_right _ _ _ (and_right _ _ _ actual))].
Qed.
Local Lemma retained_ren b x e t l A y h fee L H a c up al bl f:
 rename_formula f(retained b x e t l A y h fee L H a c up al bl)=
 retained(rr f b)(rn f x)(rn f e)(rn f t)(rn f l)(rn f A)(rn f y)(rn f h)(rn f fee)(rn f L)(rn f H)(rn f a)(rn f c)(rn f up)(rn f al)(rn f bl).
Proof.
 unfold retained,ArithmeticRankedRedexProgram.binder_stamp;cbn[rename_formula].
 rewrite ArithmeticFusedRetainedLambda.fields_ren,!ArithmeticCallSyntax.pair_rename,!ArithmeticStampCopyProgram.copied_rename;reflexivity.
Qed.

(** The true-role launch carries the original operator's own product formation.
    The comparison tests the physical lambda head only after opening the
    quantified view of the return from ((fn x) sibling). *)
Theorem at_launch G Q Pol X0 Z0 P0 (w0:fs) K0 Y0 addr0 D0 e kind (s r v b o:fs)
 I U V C oh th F T R budget room ctrl layout copy mark flag fn x result uf lf ux mx
 a c up al bl sibling (launch:fs)
 (p:=fixed e)(q:=family e)(d:=e 4)(sigma:=env p)(n:=v 0)
 (Z:=subst_term sigma Z0)(X:=sx sigma X0)(P:=ArithmeticOffsetSubstitutionSetup.subst_parameters sigma P0)(w:=ss sigma w0)
 (K:=subst_parameters sigma K0)(Y:=subst_parameters sigma Y0)(D:=subst_term sigma D0)(base:=ss sigma addr0)(addr:=ad n base)(E:=addr 1)
 (motive:=mon(clocked Q Pol)X0 Z0 P0 w0 K0 Y0 addr0 D0(w0 3)(w0 4)(w0 5))
 (dl:=ArithmeticFusedSelectedSpineSyntax.data launch)(hd:=s 6)(fee:=r 14)
 (event:ArithmeticDevelopedPhysicalCopyRules.firing G X Z P w K Y base D I U V C oh th F T R budget room ctrl p q d kind s r layout copy mark flag Q Pol)
 (aligned:ArithmeticUniformSweep.aligned e)(ih:derives G(prefix motive e(app(s 2)(s 3))))
 (machine:derives G(valid b))(step:derives G(parts b beta v))(dep:derives G(Eq n(s 1)))
 (place:derives G(Eq(app(v 1)(v 2))(s 2)))(lab:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))
 (original:derives G(orig X(Succ n)E fn x result o))
 (left:derives G(reg X Z P w addr fn(o 10)uf lf(pi(o 0)(o 1))(o 9)(o 11)))(lt:track G p(addr 4)uf lf n(v 1)(v 3))
 (chosen:derives G(hit(ArithmeticFusedSelectedQuerySource.box w)(addr 3)fn))
 (right:derives G(reg X Z P w addr x(o 12)ux mx(o 0)(o 3)(o 13)))(rt:track G p(addr 4)ux mx n(v 2)(v 4))
 (packet:derives G(retained b(v 8)(v 10)(v 11)(v 17)(r 2)(r 3)hd fee(r 10)(r 11)a c up al bl))
 (selected:derives G(hit(box b)one c))
 (issued:derives G(ArithmeticFusedSelectedQuerySource.source X addr launch))
 (origin:derives G(Eq(launch 0)(app(app fn x)sibling))):
 ArithmeticDevelopedReturnPrices.prices G p d(s 1)(r 9)mark(s 10)(dl 3)(dl 5).
Proof.
 pose(frame:=ArithmeticDevelopedEnclosingCalleeEdge.registered event).
 pose(own:=ArithmeticDevelopedEnclosingCalleeEdge.observers G frame).
 pose(extend_event:=@ArithmeticDevelopedPhysicalCopyRules.later G X Z P w K Y base D I U V C oh th F T R budget room ctrl p q d kind s r layout copy mark flag Q Pol event).
 destruct event as [[grant ready root decl rs stamp scene my] level money lower outer edges sons fr alg cp post lhs rhs].
 pose(root_depth:=transitivity _ _ _ _ dep level).
 pose(cfg:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs)).
 pose(models:=and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 outer)).
 pose(raw0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edges))).
 pose(raw1:=ArithmeticParallelPassNodeAgreement.input _ _ _ _ _ _ (symmetry _ _ _ place)raw0).
 pose(real:=ArithmeticFusedSymbolicSweepErasure.depth_at _ _ _ _ _ _ (symmetry _ _ _ dep)raw1).
 pose(kids:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ _ _ _ (and_left _ _ _ models)(ArithmeticUniformSweepSite.source_scoped outer)).
 assert(sc:derives G(ArithmeticUniformSweepInduction.scope p n(app(v 1)(v 2))))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ kids)];eqs).
 pose(ends:=ArithmeticDevelopedEnclosingCallerChildren.at_children G p q b d v _ (ArithmeticUniformSweepSite.supplied0 outer)machine step sc real).
 pose(both:=ArithmeticDevelopedEnclosingCutoffLift.at_registered G Q Pol X0 Z0 P0 w0 K0 Y0 addr0 D0(w0 3)(w0 4)(w0 5)e kind s(r 9)v b
  x(o 12)ux mx(o 0)(o 3)(o 13)aligned outer ih own machine step dep place lab(and_left _ _ _ (and_right _ _ _ ends))root_depth right rt).
 pose(before_op:=ArithmeticDevelopedEnclosingBodyQuery.at_registered_input G X Z P w I U D V C oh th addr p v fn(o 10)uf lf(pi(o 0)(o 1))(o 9)(o 11) grant left lt chosen root_depth).
 pose(end_op:=ArithmeticDevelopedSignedMarkedPass.at_operator G X Z b n D(v 1)V(v 3)(lam(v 7)(v 11))(ArithmeticRankedRedexProgram.binder_stamp(v 14)(v 15)(v 16)(v 17))cfg(and_left _ _ _ machine)before_op(and_left _ _ _ step)).
 pose(label:=ArithmeticRankedRedexProgram.binder_stamp(v 14)(v 15)(v 16)(v 17)).
 pose(eterm:=ArithmeticBinaryConstructors.binary_equal G TLam _ _ _ _ (eq_reflexivity G(v 7))(and_left _ _ _ (and_left _ _ _ packet))).
 assert(marked_op:derives G(node X Z n D(lam(v 7)(lam a c))V label))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ end_op)];eqs).
 pose(anchor:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ left))).
 assert(grids:derives G(ArithmeticDevelopedSourceChecks.models X w))by field grant.
 pose(marked:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ left)))).
 pose(same:=ArithmeticFusedOccurrenceCopyBetaEdge.selected G(ArithmeticFusedSelectedQuerySource.box w)(addr 3)(addr 5)(w 6)fn(o 10)uf lf (and_right _ _ _ (and_right _ _ _ grids))marked chosen).
 destruct(ArithmeticDevelopedRegisteredChildren.track_source _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ same)(and_right _ _ _ same)lt)as [[first last]route].
 assert(fund:derives G(ArithmeticFusedSelectedPathStart.funded X P w))by field grant. pose(tableP:=and_left _ _ _ fund).
 pose(zero:=and_left _ _ _ (ArithmeticDevelopedRootCallee.returned G X P w(addr 0)E(addr 2)(addr 3)(addr 4)(addr 5)(w 6)p n(v 1)(v 3)tableP anchor root_depth first last route)).
 pose(law:=ArithmeticDevelopedDeclarationPolicy.purchase G X w V ready root decl).
 pose(whole:=ArithmeticDevelopedRegisteredDomain.whole G X P w(addr 2)(addr 0)E(addr 3)(addr 4)(addr 5)fn x result o V cfg
   (and_right _ _ _ (and_right _ _ _ grids))law anchor ltac:(exact original)chosen zero).
 pose(typings:=ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ grant).
 pose(here_scene:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ root_depth)scene).
 pose(pieces:=and_left _ _ _ (and_right _ _ _ original)).
 assert(cut:derives G(Le(w 4)n))by(eapply right_equality;[exact(and_left _ _ _ (and_right _ _ _ here_scene))|apply ArithmeticDigitBounds.extend_left]).
 pose(modelM:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 assert(nv:derives G(nf(dst F T R)n V)).
 { eapply ArithmeticDevelopedDeclaredComponentGrades.normal_type;[exact rs|].
   eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ typings)];eqs. }
 pose(nw:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs(and_left _ _ _ (and_right _ _ _ pieces))).
 (* Recover the source operator typing and open its application rule. *)
 pose(launchOrigin:=and_left _ _ _ (and_right _ _ _ issued)).
 pose(data0:=and_left _ _ _ (and_right _ _ _ launchOrigin)).
 assert(asked:derives G(ty(source X)(Succ n)E(app(app fn x)sibling)(pi(dl 0)(dl 1)))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ data0)];eqs. }
 pose(rootNormal:=and_left _ _ _ (and_left _ _ _ launchOrigin)).
 pose(operatorNormal:=ArithmeticFusedZeroHead.first G(source X) ArithmeticBinaryConstructors.AppNode(Succ n)(launch 0)(launch 1)cfg rootNormal).
 assert(termNormal:derives G(nf(source X)(Succ n)(app(app fn x)sibling)))by(eapply ArithmeticFactTransport.transport;[|exact operatorNormal];eqs).
 pose(argNormal:=ArithmeticFusedZeroHead.second G(source X) ArithmeticBinaryConstructors.AppNode(Succ n)(app fn x)sibling cfg termNormal).
 assert(copyModel:derives G(cm(box b)))by exact(and_right _ _ _ machine).
 assert(registeredType:derives G(Eq(o 0)(pi(dl 0)(dl 1)))).
 { apply symmetry.
   eapply(ArithmeticNormalizedApplicationOrigin.observe G(source X)(Succ n)E(app fn x)sibling(pi(dl 0)(dl 1))_ cfg asked argNormal).
   intros J f A B ca ai cb bi rawParent read0 argRead m parentRule;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
   pose(parentRow:=fun k=>nth k[A;B;ca;ai;cb;bi;rawParent;read0;argRead]Zero).
   pose proof(m _ marked_op)as opRow;rewrite ArithmeticFusedSelectedTypedMark.row_ren,!ArithmeticBinaryConstructors.binary_rename in opRow.
   pose(wk1:=m _ whole);rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in wk1.
   rewrite !ArithmeticBinaryConstructors.binary_rename in parentRule.
   exact(at_binders J(rx f X)(rn f Z)(rm f(dst F T R))(rn f n)(rn f(w 4))(rn f E)(rn f D)(rn f fn)(rn f x)(rn f sibling)(rn f result)(pi(rn f(dl 0))(rn f(dl 1)))(rr f o)parentRow(rn f(v 7))(rn f a)(rn f c)(rn f V)(rn f label)(rr f(box b))
     ltac:(carry m cfg)ltac:(carry m modelM)ltac:(later m (and_left _ _ _ before_op))opRow ltac:(carry m original)parentRule(m _ cut)ltac:(carry m nv)ltac:(carry m nw)wk1 ltac:(later m copyModel)ltac:(later m selected)). }
 assert(prices:derives G(form(source X)(Succ n)E(dl 0)(dl 1)(dl 2)(dl 3)(dl 4)(dl 5)))by(apply and_intro;apply and_intro;field data0).
 pose(id:=returned_operand G b v r hd fee a c up al bl p kind s d layout machine packet selected fr).
 assert(scope0:derives G(raw(p 3)(Succ(p 1))Scope[n;v 8]))by exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ends))).
 intros J f A B al1 bl1 ag bg dom ah bh m literal view.
 pose(ev:=extend_event J f m).
 pose(frameJ:=ArithmeticDevelopedEnclosingCalleeEdge.registered ev).
 pose(pm:=ArithmeticRankedOccurrenceInduction.lift_model G(pars p)J f m (and_left _ _ _ (and_right _ _ _ models))).
 pose(rd:=ArithmeticDevelopedSweepPriceQuery.use J(source(rx f X))(Succ(rn f n))(rn f E)(rr f p)(rn f n)(rn f(o 0))(rn f(v 2))(rn f(v 4))(rn f(v 8))(rn f(v 10))
  (rn f(dl 0))(rn f(dl 1))(rn f(dl 2))(rn f(dl 3))(rn f(dl 4))(rn f(dl 5))A B
  ltac:(pose proof(m _ (and_left _ _ _ (and_left _ _ _ both)))as z;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in z;exact z)
  (transitivity _ _ _ _ (symmetry _ _ _ (m _ id))literal)
  ltac:(pose proof(m _ registeredType)as z;cbn[rename_formula]in z;rewrite ArithmeticBinaryConstructors.binary_rename in z;exact z)
  ltac:(later m prices)ltac:(later m (and_right _ _ _ both))).
 pose(finalRead:=ArithmeticDevelopedEnclosingCutoffLift.through_lift J frameJ(rr f b)(rr f v)(pars(rr f p))(rn f(p 1))(rn f(p 3))(rn f hd)(rn f fee)(rn f a)(rn f c)(rn f up)(rn f al)(rn f bl)(rn f(dl 3))(rn f(dl 5))
  ltac:(pose proof(m _ machine)as z;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in z;exact z)
  ltac:(pose proof(m _ packet)as z;rewrite retained_ren in z;exact z)ltac:(later m selected)pm rd
  ltac:(carry m (and_left _ _ _ models))ltac:(pose proof(m _ scope0)as z;rewrite ArithmeticCheckerFacts.fact_rename in z;exact z)).
 exact(at_view J(rr f p)(rn f d)(rn f(s 1))(rn f(r 9))(rn f mark)(rn f(s 10))(rn f(dl 3))(rn f(dl 5))
  A B al1 bl1 ag bg dom ah bh pm(and_right _ _ _ finalRead)literal view).
Qed.
End ArithmeticDevelopedEnclosingCutoffPrices.
Print Assumptions ArithmeticDevelopedEnclosingCutoffPrices.at_typed_return.
Print Assumptions ArithmeticDevelopedEnclosingCutoffPrices.original_classifier.
Print Assumptions ArithmeticDevelopedEnclosingCutoffPrices.returned_operand.
Print Assumptions ArithmeticDevelopedEnclosingCutoffPrices.at_launch.
