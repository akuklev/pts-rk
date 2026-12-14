(** Follow the application and operand through the actual selected sweep.
    Their independently paid reads have the same value at that firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticFactTransport ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticSelectedStampWitness ArithmeticSubstitutionCrossModel
 ArithmeticSuperdevelopmentComparisonTables ArithmeticGuardedSubstitutionSweep ArithmeticDevelopedReadbackSupply ArithmeticFusedMarkedCalleeGrades
 ArithmeticSuperdevelopment ArithmeticSuperdevelopmentBinder ArithmeticCapturedBetaEndpoint ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticParallelPassObservation
 ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRootOperand ArithmeticDevelopedSourcePolicy
 ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent ArithmeticCapturedBinderRows ArithmeticDevelopedPhysicalQueryMotive
 ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedPhysicalStructuralRules ArithmeticDevelopedPhysicalSourceQueries ArithmeticDevelopedSelectedParentRows
 ArithmeticDevelopedDestinationQueries ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource
 ArithmeticFusedOccurrenceCopySweep ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedSelectedBetaQueries ArithmeticDevelopedEndpointPriceQuery
 ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformSweepProvenance ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticRankedGradeFunctionality ArithmeticRankedRedexCases
 ArithmeticStampCopySupply ArithmeticOccurrenceCopyCarrier ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead ArithmeticUniformStampObservers ArithmeticUniformRankedNodes.
Module ArithmeticDevelopedSelectedFiringRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation edge:=ArithmeticParallelPassObservation.obs.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation app:=(binary TApp).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation ep:=ArithmeticDevelopedEndpointPriceQuery.query. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Lemma joined G K q n t x z y d e V U
 (mk:derives G(conditions K))(fq:derives G(frame q))(left:derives G(edge q n t z))(right:derives G(edge q n x y))
 (meet:derives G(Eq z y))(pr:derives G(read K n t d V))(ch:derives G(read K n x e U)):derives G(Eq V U).
Proof.
 pose(W:=Add(q 0)(q 2)).
 eapply(ArithmeticSuperdevelopmentComparisonTables.tables G W Zero);intros J f R H unused move mr mh _.
 pose(q1:=rr f q);pose(Q:=rm f K).
 pose(fq1:=ltac:(lift move fq ArithmeticParallelPassObservation.frame_rename):derives J(frame q1)).
 pose(left1:=ArithmeticGuardedSubstitutionSweep.promote_body J q1(rn f W)R H(rn f n)(rn f t)(rn f z)
  fq1 mr mh(ArithmeticAdditionCancellation.extend_right _ _ _)(ArithmeticDigitBounds.extend_left _ _ _)ltac:(lift move left ArithmeticParallelPassObservation.obs_rename)).
 pose(right1:=ArithmeticGuardedSubstitutionSweep.promote_body J q1(rn f W)R H(rn f n)(rn f x)(rn f y)
  fq1 mr mh(ArithmeticAdditionCancellation.extend_right _ _ _)(ArithmeticDigitBounds.extend_left _ _ _)ltac:(lift move right ArithmeticParallelPassObservation.obs_rename)).
 eapply(ArithmeticDevelopedReadbackSupply.forward J Q true(rn f n)(rn f t)(rn f d)(rn f V)(rn f z)(rn f W)(rn f W)R H _
  ltac:(lift move mk conditions_rename)ltac:(lift move pr ArithmeticTypedSourcePackets.read_rename)mr mh left1).
 intros I g M c more mm inc price after.
 pose proof(more _ (move _ meet))as eq0;cbn[rename_formula]in eq0.
 assert(hit:derives I(read M(rn g(rn f n))(rn g(rn f y))c(rn g(rn f V))))by(eapply ArithmeticFactTransport.transport;[|exact after];eqs).
 apply symmetry.
 eapply(ArithmeticFusedMarkedCalleeGrades.optional I(rm g Q)M(rn g(rn f W))(rn g R)(rn g(rn f W))(rn g H)(rn g(rn f n))
  (rn g(rn f x))(rn g(rn f y))(rn g(rn f e))c(rn g(rn f U))(rn g(rn f V))).
 - pose proof(move _ mk)as ck;rewrite conditions_rename in ck;lift more ck conditions_rename.
 - exact mm.
 - lift more mr ArithmeticCheckerFacts.model_rename.
 - lift more mh ArithmeticSuperdevelopment.model_rename.
 - lift more right1 ArithmeticSuperdevelopmentBinder.observed_rename.
 - pose proof(move _ ch)as r0;rewrite ArithmeticTypedSourcePackets.read_rename in r0;lift more r0 ArithmeticTypedSourcePackets.read_rename.
 - exact hit.
Qed.
Lemma at_input G X Z P w I U D V C oh th a t T l u b g h p n physical mark K raw script value
 (auth:derives G(grant X Z P w I U D V C oh th))(level:derives G(Eq n(w 3)))
 (node:derives G(reg X Z P w a t l u b T g h))(prefix:track G p(a 4)u b n physical mark)
 (mk:derives G(conditions K))(actual:derives G(row K n(w 4)(w 5)t raw script value)):
 derives G(read K n physical script value).
Proof.
 destruct prefix as [[start last]past].
 pose(copy:=ArithmeticDevelopedRootOperand.at_entry G X Z P w p a t T l u b g h n physical mark
   (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ auth))))level node start last past).
 pose(cp:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ copy))).
 pose(iv:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 pose(same:=ArithmeticSubstitutionCrossModel.unique G(syntax_bound K)(syntax_table K)((box w)0)((box w)1)(w 4)(w 5)t raw physical
   (original_model _ _ mk)(and_left _ _ _ (ArithmeticDevelopedRegisteredOperandCopy.copies iv))(and_left _ _ _ actual)(and_left _ _ _ cp)).
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ actual)];eqs.
Qed.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Lemma selected G p s r d old F Copy label flag
 (fr:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (align:derives G(ArithmeticUniformSweepBetaSource.align s r))
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy label flag))
 (post:derives G(ArithmeticUniformSweepBeta.post p s r d label flag))
 (body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(And(Eq(r 9)(r 6))(And(Eq label(r 7))(And(Eq(s 10)(s 7))(Le(Succ(s 10))(s 6))))).
Proof.
 pose(q:=ArithmeticOccurrenceCopyCarrier.fields(r 0)(r 1)(ArithmeticStampCopySupply.copy_cap(ArithmeticUniformSweepBetaSource.worker p s r d))Copy).
 assert(machine:derives G(ArithmeticOccurrenceCopyDescent.models q))by(apply and_intro;[exact(ArithmeticUniformSweepBetaSource.operation_model _ _ _ _ _ _ _ fr)|exact(and_left _ _ _ cp)]).
 assert(move:derives G(ArithmeticOccurrenceCopyDescent.move q Zero(r 6)(r 7)(r 3)(r 11)(r 9)label))by(apply and_intro;[exact(ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ fr)|exact(and_left _ _ _ (and_right _ _ _ cp))]).
 eapply or_elim;[exact(ArithmeticFusedOccurrenceCopyChoice.both_shapes G true q Zero(r 6)(r 7)(r 3)(r 11)(r 9)label machine move fired)|apply false_elim;eapply imp_elim;[apply under;exact body|apply here]|].
 match goal with |-derives (?H::?L) _=>pose(J:=H::L);pose(up:=fun B(k:derives G B)=>under L H _ k);
 pose(ids:=and_right _ _ _ (and_right _ _ _ (here L H)))end.
 pose(eq0:=and_left _ _ _ ids);pose(el:=and_right _ _ _ ids).
 pose(raw:=up _ (and_left _ _ _ post)).
 assert(rank:derives J(ArithmeticRankedRedexCases.entry (ArithmeticUniformRankedNodes.pars p) d(s 1)(r 6)(r 7)(s 10)flag)).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ raw)];eqs. }
 pose(md:=up _ (and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr)))).
 pose(grade:=ArithmeticRankedGradeFunctionality.unique J(ArithmeticUniformRankedNodes.pars p)(ArithmeticUniformRankedNodes.pars p)
  d(s 1)d(s 1)(r 6)(r 7)(s 10)flag(s 7)(r 8)md md rank(up _ (and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ fr))))).
 apply and_intro;[exact eq0|apply and_intro;[exact el|apply and_intro;[exact grade|]]].
 eapply ArithmeticOrderDeductions.left_equality;[apply successor,symmetry;eapply transitivity;[exact grade|exact(up _ (and_left _ _ _ align))]|].
 apply up;field(ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
Qed.
Section AtCall.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_children fn x W o l u m g h ux mx pa hp value ax hx argval cu hu A
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(parent:derives G(reg X Z P w address(app fn x)l u m W g h))
 (pref:track G p(a 4)u m n(phys s)(tag s))(child:derives G(reg X Z P w address x(o 12)ux mx(o 0)(o 3)(o 13)))
 (right_path:track G p(a 4)ux mx n(s 3)(s 5))
 (subject:derives G(row K n(w 4)(w 5)(app fn x)pa hp value))(arg:derives G(row K n(w 4)(w 5)x ax hx argval))
 (domain:derives G(row K n(w 4)(w 5)(o 0)cu hu A))(choose:derives G(Eq(r 9)(r 6)))(label:derives G(Eq mark(r 7))):
 derives G(ep(obs X)K M(a 1)D p n(w 4)(w 5)W(phys s)(tag s)(pair(r 9)mark)).
Proof.
 destruct ev as [[auth ready root decl res paid place my]level money ih site es kids fr align cp post lhs rhs].
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res).
 pose(left:=at_input G X Z P w I U D V C oh th address(app fn x)W l u m g h p n(phys s)(tag s)K pa hp value auth level parent pref mk subject).
 pose(right:=at_input G X Z P w I U D V C oh th address x(o 0)(o 12)ux mx(o 3)(o 13)p n(s 3)(s 5)K ax hx argval auth level child right_path mk arg).
 pose(details:=and_right _ _ _ (and_right _ _ _ es)).
 pose(id0:=joined G K q n(phys s)(s 3)(r 9)(r 6)hp hx value argval mk
  (and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 site)))(ArithmeticUniformSweepSite.real site)
  (and_left _ _ _ (and_right _ _ _ details))choose left right).
 assert(pr:derives G(row K n(w 4)(w 5)(app fn x)pa hp argval)).
 { apply and_intro;[exact(and_left _ _ _ subject)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ subject)];eqs]. }
 destruct right_path as [[start last]past].
 pose(answer:=ArithmeticDevelopedPhysicalSourceQueries.use _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rhs child start last past).
 exact(ArithmeticDevelopedSelectedParentRows.on_endpoint G X K M F T R b v ctrl n(w 4)(a 1)D(w 5)fn x W o pa hp ax hx argval cu hu A p(s 3)(s 5)(phys s)(tag s)(r 6)(r 7)(r 9)mark
   res paid(ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place)caller pr arg domain choose label
   (and_right _ _ _ (ArithmeticFusedOccurrenceCopySweep.inputs _ _ _ _ _ _ _ kids))(and_right _ _ _ answer)).
Qed.
Theorem at_selected fn x W o l u m g h ux mx pa hp value ax hx argval cu hu A cw hw B Y
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(parent:derives G(reg X Z P w address(app fn x)l u m W g h))
 (pref:track G p(a 4)u m n(phys s)(tag s))(child:derives G(reg X Z P w address x(o 12)ux mx(o 0)(o 3)(o 13)))
 (right_path:track G p(a 4)ux mx n(s 3)(s 5))
 (subject:derives G(row K n(w 4)(w 5)(app fn x)pa hp value))(arg:derives G(row K n(w 4)(w 5)x ax hx argval))
 (domain:derives G(row K n(w 4)(w 5)(o 0)cu hu A))(cod:derives G(row K n(w 4)(w 5)W cw hw B))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(ArithmeticDevelopedSelectedBetaQueries.both(obs X)K Y(Succ n)(a 1)D p n(w 4)(w 5)W(phys s)(tag s)(r 9)mark).
Proof.
 pose(event0:=ev);destruct event0 as [[auth ready root decl res paid place m0]level money ih site es kids fr align cp post lhs rhs].
 pose(sel:=selected G p s r d kind F0 Copy mark flag fr align cp post body fired).
 pose(ans:=at_children fn x W o l u m g h ux mx pa hp value ax hx argval cu hu A caller parent pref child right_path subject arg domain
 (and_left _ _ _ sel)(and_left _ _ _ (and_right _ _ _ sel))).
 pose(loc:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place).
 pose(data:=and_left _ _ _ (and_right _ _ _ caller)).
 assert(typed:derives G(ArithmeticTypedEnvironmentSyntax.typing(obs X)(Succ n)(a 1)(app fn x)W))by field(and_left _ _ _ caller).
 apply and_intro.
 - eapply(ArithmeticDevelopedDestinationQueries.from_endpoint G(obs X)K F T R b v ctrl n(w 4)(a 1)D(w 5)(app fn x)W(o 4)cw hw B p(phys s)(tag s)(r 9)mark res paid loc typed);
   [field data|exact cod|exact ans].
 - exact(ArithmeticDevelopedDestinationQueries.to_checker G(obs X)K F T R b v ctrl n(w 4)(a 1)D(w 5)(app fn x)W p(phys s)(tag s)(r 9)mark Y res paid loc typed my ans).
Qed.
End AtCall.
End ArithmeticDevelopedSelectedFiringRows.
Print Assumptions ArithmeticDevelopedSelectedFiringRows.at_children.
Print Assumptions ArithmeticDevelopedSelectedFiringRows.selected.
Print Assumptions ArithmeticDevelopedSelectedFiringRows.at_selected.
