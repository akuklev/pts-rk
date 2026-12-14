(** Purchase the physical beta's subject on its remaining sweep clock.
    The output label and flag come from the copy performed by this pass. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticUniformSweepProvenance ArithmeticUniformSweepSite
 ArithmeticUniformSweepInduction ArithmeticUniformSweepWitness ArithmeticUniformSweepBetaSource ArithmeticUniformHistoryStamp
 ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedSelectedOrigins
 ArithmeticDevelopedBookedChart ArithmeticDevelopedBookedRead ArithmeticProjectedSweepWindow ArithmeticProjectedRawInput
 ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum ArithmeticProjectedNormalSweeps
 ArithmeticProjectedNestedHistories ArithmeticDevelopedCompactPackage ArithmeticDevelopedPhysicalOperandPredecessor
 ArithmeticFusedCopiedFactorRead ArithmeticFusedCountedObserver ArithmeticReadbackCommonChain ArithmeticUniformSubstitutionReadback ArithmeticFusedCalleeReceipt ArithmeticFusedDomainQuotation
 ArithmeticFusedOuterCompareRows ArithmeticFusedPathDeclarationSquarePrice ArithmeticTermTowerBounds ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticPairDeductions ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopyInterface ArithmeticCallSyntax ArithmeticUniformLambdaView ArithmeticFusedPathDeclarationNestedLambda ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticSelectedLambdaComparison ArithmeticLambdaClassifierComponents ArithmeticTypedModelSyntax ArithmeticTypingOffsetSetup ArithmeticSelectedProductRoot ArithmeticFreshProductGrades ArithmeticSelectedDeclarationTransport ArithmeticTypingOffsetParameters
 ArithmeticTypingShiftSetup ArithmeticFusedPathDeclarationProductReceipt ArithmeticSelectedVariableClassifier ArithmeticDevelopedCertifiedShift
 ArithmeticDevelopedDeclarationLink ArithmeticBetaProductTyping ArithmeticGreedyClassifierGrades ArithmeticRankedLookupInterfaces
 ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax ArithmeticArgumentPruning ArithmeticNormalizedProgram
 ArithmeticSelectedStampPrefixSupply ArithmeticSelectedStampSupply ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticFusedSelectedOperandLookup ArithmeticFusedSelectedIndexedEndpoint ArithmeticDevelopedQueryInclusion ArithmeticFusedScopedRaw
 ArithmeticCapturedBetaEndpoint ArithmeticDiscreteOrder ArithmeticSubstitutionCrossModel ArithmeticFactTransport ArithmeticTypedSourcePackets ArithmeticCapturedBinderRows ArithmeticHereditaryNormalSyntax ArithmeticSelectedStampLeaves ArithmeticFusedCompactVariableOrigin ArithmeticPolynomialWorkerScope ArithmeticBinaryConstructors ArithmeticFusedSelectedIndexedSigned ArithmeticDevelopedIndexedRead
 ArithmeticSelectedDeclarationHead ArithmeticSelectedStampWitness ArithmeticSourceBinderOffsets ArithmeticFusedRetainedCalleeFormation
 ArithmeticFusedZeroHead ArithmeticDevelopedPhysicalOperandTransport ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOccurrenceCopyTreeLive ArithmeticWorkerBodyLabelledLambda.
From PTSrk.SelfConsistency Require Import
 ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticDevelopedPhysicalOperandWorker ArithmeticDevelopedSelectedContractum
 ArithmeticFusedOperandScene ArithmeticFusedOperandStamp ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedReturnGradeInduction ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicOffsetRoot ArithmeticLiftedPassConstructors
 ArithmeticNeutralClassifierReadback ArithmeticReadbackWitness ArithmeticTypedSourceApplicationReadback ArithmeticTypingRowDescent.
Module ArithmeticDevelopedPhysicalOperandJoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn := rename_term.
Local Abbreviation rr := ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lex := ArithmeticFusedSelectedOrigins.motive.
Local Abbreviation clocked := ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation booked := ArithmeticDevelopedBookedChart.booked.
Local Abbreviation good := ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation site := ArithmeticUniformSweepSite.site.
Local Abbreviation app := ArithmeticRankedRedexProgram.Application.
Local Abbreviation src := ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation ctrl := ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation observed := ArithmeticDevelopedPhysicalOperandPredecessor.observed.
Local Abbreviation raw := ArithmeticProjectedRawInput.value.

Lemma post_chart G R P p q d n before label g flag out mark h
 (supply:derives G(ArithmeticUniformSweepSite.supplied p q d))
 (permit:derives G(ArithmeticUniformSweepSite.allowed(clocked R P)p q))
 (store:derives G(ArithmeticLiftedPassStorage.ready p q))
 (scope:derives G(ArithmeticUniformSweepInduction.scope p n out))
 (edge:derives G(ArithmeticUniformSweepWitness.payload(clocked R P)p d n before label g flag out mark h)):
 derives G(And(booked p q d n out mark g h)(good R p n out mark)).
Proof.
 pose(destination:=and_left _ _ _ (and_right _ _ _ edge)).
 assert(root:derives G(ArithmeticUniformSweepWitness.origin lex p n out mark g h)).
 { do 5 eapply and_left;exact destination. }
 pose(tracked:=and_intro _ _ _ (and_left _ _ _ (and_left _ _ _ edge)) root).
 apply and_intro.
 - apply and_intro;[exact store|apply and_intro;[apply and_intro;[exact supply|apply and_intro]|exact(and_intro _ _ _ scope tracked)]].
   + do 5 eapply and_left;exact permit.
   + exact(ArithmeticUniformHistoryStamp.pack G lex p d n out mark g h scope tracked).
 - exact(ArithmeticFusedOccurrenceCopyDeep.root G (ArithmeticFusedOccurrenceCopyPolicy.gate P) R p n out mark g h destination).
Qed.

Theorem at_firing G K R P e mid len v pass p d old s r F
 (q:=ctrl(dst v)pass)(alg:ArithmeticUniformSweepProvenance.rules(clocked R P))
 (call:site G(clocked R P)p q d(app old)s(r 9))
 (edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (children:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))
 (frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (window:ArithmeticProjectedSweepWindow.paid G e mid len v)(tables:derives G(ArithmeticParallelPassBounds.ready(dst v)pass))
 (nn:derives G(Le(s 1)(src mid)))(value:raw G(src mid)(s 1)Zero(r 6)(r 3)(r 9))
 (deadline:derives G(Le d len))(mk:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K)):
 derives G(And(Eq(s 0)(Succ d))(observed K(s 1)(r 6)(r 3)(r 9))).
Proof.
 apply and_intro;[exact(ArithmeticUniformSweepSite.cap call)|].
 pose(supply:=ArithmeticUniformSweepSite.supplied0 call).
 pose(scope:=ArithmeticUniformSweepSite.destination G p q d _ _ _ supply(ArithmeticUniformSweepSite.source_scoped call)(ArithmeticUniformSweepSite.real call)).
 pose(permit:=ArithmeticUniformSweepSite.enabled call).
 assert(store:derives G(ArithmeticLiftedPassStorage.ready p q)).
 { eapply ArithmeticLiftedPassInvariant.graphs;exact permit. }
 pose(answer:=ArithmeticUniformSweepProvenance.contracted G(clocked R P)p q d old s r F alg call edges children frame).
 eapply ArithmeticUniformSweepWitness.open_output;[exact answer|].
 intros J f mark h m edge;rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 pose(chart:=post_chart J R P(rr f p)(rr f q)(rn f d)(rn f(s 1)) _ _ (rn f(s 10)) Zero (rn f(r 9))mark h
   ltac:(lift m supply ArithmeticUniformSweepSite.supplied_ren)ltac:(lift m permit ArithmeticUniformSweepSite.allowed_ren)
   ltac:(lift m store ArithmeticLiftedPassStorage.ready_ren)ltac:(pose proof(m _ scope)as sc;unfold ArithmeticUniformSweepInduction.scope in sc;rewrite fact_rename in sc;exact sc)edge).
 pose(control:=ArithmeticDevelopedBookedRead.control f v pass).
 pose proof(and_left _ _ _ chart)as start;rewrite(ArithmeticDevelopedBookedRead.booked_control _ _ _ _ _ _ _ _ _ control)in start.
 pose proof(m _ (ArithmeticFusedOccurrenceCopyPolicy.permission _ _ _ _ _ _ _ _ _ call))as gate.
 rewrite ArithmeticUniformSweepSite.allowed_ren,(ArithmeticDevelopedBookedRead.gate_control _ _ _ _ control)in gate.
 eapply(ArithmeticDevelopedPhysicalOperandPredecessor.at_clock J(rename_parameters f K) R P _ (moved f mid)(rn f len)(rn f v)
   (ArithmeticParallelPassBounds.acted f pass)(rr f p)(rn f d)(rn f(s 1))(rn f(r 6))(rn f(r 3))(rn f(r 9))mark(rn f(s 10))h).
 - exact start.
 - exact(and_right _ _ _ chart).
 - exact(ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m window).
 - pose proof(m _ tables)as t;rewrite ArithmeticParallelPassBounds.ready_rename in t;unfold dst in t;rewrite ArithmeticTermTowerBounds.iterate_rename in t;exact t.
 - pose proof(m _ nn)as t;cbn[rename_formula]in t;rewrite ArithmeticProjectedNormalSweeps.source_ren in t;exact t.
 - pose(t:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m value);rewrite ArithmeticProjectedNormalSweeps.source_ren in t;exact t.
 - exact(m _ deadline).
 - exact gate.
 - exact alg.
 - lift m mk conditions_rename.
 - lift m fund ArithmeticDevelopedCompactPackage.funded_ren.
Qed.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation priced := ArithmeticFusedCalleeReceipt.priced.
Local Abbreviation row := ArithmeticCapturedBinderRows.row.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation obs := ArithmeticSelectedStampWitness.obs.
Local Abbreviation formed := ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation extD := (binary GExtend).
Local Opaque ArithmeticTermTowerBounds.iterate.

Lemma counted G P n x h z (mp:derives G(conditions P))(rd:derives G(read P n x h z)):
 derives G(ArithmeticFusedCountedObserver.packet(ArithmeticReadbackCommonChain.limit(syntax_bound P)(normal_bound P))n x h z).
Proof.
 apply ArithmeticFusedCountedObserver.build;intros J f R N H S O m common _.
 rewrite ArithmeticUniformSubstitutionReadback.readback_limit_rename in common|-*.
 pose(P1:=rename_parameters f P). pose(checked:=ltac:(lift m mp conditions_rename):derives J(conditions P1)).
 eapply(ArithmeticReadbackCommonChain.export J(syntax_bound P1)(normal_bound P1)(syntax_table P1)(normal_table P1));
 [apply and_intro;[exact(original_model _ _ checked)|apply and_intro;[exact(normal_model _ _ checked)|lift m rd ArithmeticTypedSourcePackets.read_rename]]|
  exact common|apply ArithmeticReadbackCommonChain.capacity].
Qed.

(** Forward interchange from the actual physical substitution to the
    substitution with its read endpoint. The source operand can reduce. *)
Lemma forward G L P K v b n a z h t out c y W R
 (ml:derives G(conditions L))(mp:derives G(conditions P))(mk:derives G(conditions K))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius v K))
 (small:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds P(it 1150 v)))
 (limit:derives G(Le(normal_bound L)(it 2352 v)))
 (syn:derives G(Le(ArithmeticPolynomialWorkerScope.capacity b)(syntax_bound P)))
 (aux:derives G(Le(ArithmeticFusedDomainQuotation.capacity b)(normal_bound P)))
 (nb:derives G(Le(Succ n)b))(tb:derives G(Le t b))(normal:derives G(nf P(Succ n)t))
 (operand:derives G(read P n a h z))(source:derives G(read L n out c y))
 (model0:derives G(model W R(Succ W)))(copy:derives G(fact R(Succ W)Substitute[Zero;a;t;out])):
 derives G(priced K(it 3054 v)n z t y).
Proof.
 pose(quote:=ArithmeticFusedDomainQuotation.quote G P b(Succ n)t mp syn aux nb tb normal).
 eapply(ArithmeticFusedOuterCompareRows.open_quote G P(Succ n)t _ quote).
 intros J f m cost literal;rewrite ArithmeticFusedCalleeReceipt.priced_ren,ArithmeticTermTowerBounds.iterate_rename.
 pose proof(m _ small)as cap;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in cap.
 pose proof(m _ source)as old;rewrite ArithmeticTypedSourcePackets.read_rename in old.
 pose proof(m _ limit)as lim;cbn[rename_formula]in lim;rewrite ArithmeticTermTowerBounds.iterate_rename in lim.
 eapply(ArithmeticFusedCopiedFactorRead.at_reads J(rename_parameters f P)(rename_parameters f K)(rn f W)(rn f R)(rn f v)(rn f n)(rn f a)(rn f z)
   (rn f h)(rn f t)(rn f t)cost(rn f out)(rn f y)_(rn f c)).
 - lift m mp conditions_rename.
 - lift m mk conditions_rename.
 - lift m room ArithmeticFusedPathDeclarationSquarePrice.radius_ren.
 - exact cap.
 - lift m operand ArithmeticTypedSourcePackets.read_rename.
 - exact literal.
 - lift m model0 model_rename.
 - lift m copy fact_rename.
 - exact(counted _ _ _ _ _ _ ltac:(lift m ml conditions_rename)old).
 - exact(transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 old)lim).
 - exact(transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 old)lim).
Qed.

Lemma align G K n z t x y w W R (mk:derives G(conditions K))
 (model0:derives G(model W R(Succ W)))(copy:derives G(fact R(Succ W)Substitute[Zero;z;t;x]))
 (rd:derives G(priced K w n z t y)):derives G(observed K n z t x).
Proof.
 eapply(ArithmeticFusedCalleeReceipt.open_pair _ _ _ _ _ _ _ _ rd).
 intros J f u h m _ _ row0;rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 pose(K1:=rename_parameters f K).
 pose(eq0:=ArithmeticSubstitutionCrossModel.unique J(syntax_bound K1)(syntax_table K1)(rn f W)(rn f R)Zero(rn f z)(rn f t)u(rn f x)
   (original_model _ _ ltac:(lift m mk conditions_rename))ltac:(lift m model0 model_rename)(and_left _ _ _ row0)ltac:(lift m copy fact_rename)).
 eapply(ArithmeticDevelopedPhysicalOperandPredecessor.pack J K1(rn f n)(rn f z)(rn f t)(rn f x)h(rn f y)).
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ row0)| |exact(and_right _ _ _ row0)];
   repeat first[split|apply eq_reflexivity|exact eq0|exact tt].
Qed.

Theorem at_residual G L P K v b n a z h t out x W R
 (ml:derives G(conditions L))(mp:derives G(conditions P))(mk:derives G(conditions K))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius v K))
 (small:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds P(it 1150 v)))
 (limit:derives G(Le(normal_bound L)(it 2352 v)))
 (syn:derives G(Le(ArithmeticPolynomialWorkerScope.capacity b)(syntax_bound P)))
 (aux:derives G(Le(ArithmeticFusedDomainQuotation.capacity b)(normal_bound P)))
 (nb:derives G(Le(Succ n)b))(tb:derives G(Le t b))(normal:derives G(nf P(Succ n)t))
 (operand:derives G(read P n a h z))(result:derives G(observed L n a t out))
 (model0:derives G(model W R(Succ W)))(copy:derives G(fact R(Succ W)Substitute[Zero;z;t;x])):
 derives G(observed K n z t x).
Proof.
 eapply(ArithmeticDevelopedPhysicalOperandPredecessor.open_one _ _ _ _ _ _ _ result).
 intros J f c y m physical;rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 pose(L1:=rename_parameters f L). pose(P1:=rename_parameters f P). pose(K1:=rename_parameters f K).
 pose proof(m _ small)as size;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in size.
 pose proof(m _ limit)as cap;cbn[rename_formula]in cap;rewrite ArithmeticTermTowerBounds.iterate_rename in cap.
 pose proof(m _ syn)as bs;cbn[rename_formula]in bs;rewrite ArithmeticPolynomialWorkerScope.capacity_rename in bs.
 pose proof(m _ aux)as bn;cbn[rename_formula]in bn;rewrite ArithmeticFusedDomainQuotation.capacity_rename in bn.
 eapply(align J K1(rn f n)(rn f z)(rn f t)(rn f x)y _ (rn f W)(rn f R)
   ltac:(lift m mk conditions_rename)ltac:(lift m model0 model_rename)ltac:(lift m copy fact_rename)).
 eapply(forward J L1 P1 K1(rn f v)(rn f b)(rn f n)(rn f a)(rn f z)(rn f h)(rn f t)(rn f out)c y(syntax_bound L1)(syntax_table L1)
   ltac:(lift m ml conditions_rename)ltac:(lift m mp conditions_rename)ltac:(lift m mk conditions_rename)
   ltac:(lift m room ArithmeticFusedPathDeclarationSquarePrice.radius_ren)size cap bs bn(m _ nb)(m _ tb)
   ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m operand ArithmeticTypedSourcePackets.read_rename)
   (and_right _ _ _ physical)(original_model _ _ ltac:(lift m ml conditions_rename))(and_left _ _ _ physical)).
Qed.

Local Abbreviation pi := (binary TPi).
Local Abbreviation srt := (unary TSort).
Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation sorted := ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation inc := ArithmeticTypedSourceTransfer.includes.
Local Abbreviation base := ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation os := ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation ss := ArithmeticTypingShiftSetup.rename_parameters.
Local Abbreviation receipt := ArithmeticFusedPathDeclarationProductReceipt.receipt.
Local Abbreviation declared := ArithmeticDevelopedDeclarationLink.declared.
Local Abbreviation headframe := ArithmeticSelectedDeclarationHead.inputs.
Local Abbreviation grades := ArithmeticRankedLookupInterfaces.grades.
Local Ltac eqs := repeat first[split|exact tt|apply eq_reflexivity|assumption].

(** Transport the shifted and original product grades from a single
    freshly constructed lookup at index zero. *)
Lemma head_fields G P M S F n D L B c i a k b j
 (setup:derives G(headframe S F P))(sm:derives G(inc P M))(fm:derives G(inc(base F)M))
 (normal:derives G(nf P n(pi L B)))(sort0:derives G(sorted P n D(pi L B)c i))
 (original:derives G(grades P n D L B a k b j)):
 derives G(receipt M n Zero(extD D(pi L B))D L B c).
Proof.
 pose(v:=fun t=>nth t[n;D;L;B;c;i;a;k;b;j]Zero).
 assert(source:derives G(ArithmeticSelectedProductRoot.input P v)).
 { exact(and_intro _ _ _ normal(and_intro _ _ _ sort0 original)). }
 eapply(ArithmeticSelectedProductRoot.initialize G S F P v _ setup source).
 intros J f U V m root;rewrite ArithmeticFusedPathDeclarationProductReceipt.receipt_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose(M1:=rename_parameters f M). pose(Q:=base(os f F)).
 pose(gf:=ltac:(lift m fm ArithmeticTypedSourceTransfer.includes_rename):derives J(inc Q M1)).
 pose(hist:=and_right _ _ _ root). pose(look:=and_left _ _ _ root).
 pose(sort1:=and_left _ _ _ hist). pose(graded:=and_left _ _ _ (and_right _ _ _ hist)).
 eapply(ArithmeticFusedPathDeclarationProductReceipt.pack J M1 _ _ _ _ _ _ _ U V(rn f a)(rn f k)(rn f b)(rn f j)).
 apply and_intro;[exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Lookup _ gf look)|apply and_intro].
 - exact(ArithmeticTypedSourceTransfer.auxiliary _ Q M1 ArithmeticNormalizedProgram.Typing _ gf(and_left _ _ _ sort1)).
 - apply and_intro.
   + eapply ArithmeticRankedLookupInterfaces.copy;[exact gf|exact graded].
   + eapply ArithmeticRankedLookupInterfaces.copy;[lift m sm ArithmeticTypedSourceTransfer.includes_rename|lift m original ArithmeticRankedLookupInterfaces.grades_ren].
Qed.

Lemma at_shape G P M S F n D A L B c i
 (mp:derives G(conditions P))(setup:derives G(headframe S F P))(sm:derives G(inc P M))(fm:derives G(inc(base F)M))
 (normal:derives G(nf P n A))(sort0:derives G(sorted P n D A c i))(shape:derives G(Eq A(pi L B))):
 derives G(receipt M n Zero(extD D A)D L B c).
Proof.
 assert(norm:derives G(nf P n(pi L B)))by(eapply ArithmeticFactTransport.transport;[|exact normal];eqs).
 assert(sort1:derives G(sorted P n D(pi L B)c i)).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ sort0)];eqs|exact(and_right _ _ _ sort0)]. }
 eapply(ArithmeticBetaProductTyping.at_sort G P n D L B(srt c)c i _ mp norm(and_left _ _ _ sort1)(eq_reflexivity _ _)(and_right _ _ _ sort1)).
 intros J f a k b j m parts;rewrite ArithmeticFusedPathDeclarationProductReceipt.receipt_ren,ArithmeticBinaryConstructors.binary_rename.
 pose(P1:=rename_parameters f P). pose(M1:=rename_parameters f M).
 pose proof(m _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 pose proof(m _ norm)as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nn.
 pose proof(m _ sort1)as st;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in st.
 assert(pair:derives J(grades P1(rn f n)(rn f D)(rn f L)(rn f B)a k b j)).
 {repeat first[solve[field parts]|apply and_intro]. }
 pose(head:=head_fields J P1 M1(ss f S)(os f F)(rn f n)(rn f D)(rn f L)(rn f B)(rn f c)(rn f i)a k b j
   ltac:(lift m setup ArithmeticSelectedDeclarationHead.inputs_ren)ltac:(lift m sm ArithmeticTypedSourceTransfer.includes_rename)
   ltac:(lift m fm ArithmeticTypedSourceTransfer.includes_rename)nn st pair).
 eapply(ArithmeticFusedPathDeclarationProductReceipt.open0 _ _ _ _ _ _ _ _ _ _ head).
 intros H g U V a0 k0 b0 j0 later fields;rewrite ArithmeticFusedPathDeclarationProductReceipt.receipt_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(later _ sh)as equalA;cbn[rename_formula]in equalA;rewrite ArithmeticBinaryConstructors.binary_rename in equalA.
 pose(eqD:=ArithmeticBinaryConstructors.binary_equal H GExtend _ _ _ _ (eq_reflexivity _ (rn g(rn f D)))(symmetry _ _ _ equalA)).
 eapply(ArithmeticFusedPathDeclarationProductReceipt.pack _ _ _ _ _ _ _ _ _ U V a0 k0 b0 j0).
 pose(look:=and_left _ _ _ fields). pose(form0:=and_left _ _ _ (and_right _ _ _ fields)).
 pose(g1:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ fields))).
 pose(g2:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ fields))).
 cbn zeta in *;repeat rewrite ArithmeticBinaryConstructors.binary_rename in look,form0,g1,g2.
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact look];eqs|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact form0];eqs.
 - apply and_intro;[|exact g2]. apply and_intro;apply and_intro.
   + eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ g1))];eqs.
   + exact(and_right _ _ _ (and_left _ _ _ g1)).
   + eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ g1))];repeat first[split|exact tt|apply eq_reflexivity|exact eqD|apply ArithmeticBinaryConstructors.binary_equal;[exact eqD|apply eq_reflexivity]].
   + exact(and_right _ _ _ (and_right _ _ _ g1)).
Qed.

Lemma link_from_head G M n D A L B c (mm:derives G(conditions M))(hd:derives G(receipt M n Zero(extD D A)D L B c)):
 derives G(declared M n Zero(extD D A)A).
Proof.
 eapply(ArithmeticFusedPathDeclarationProductReceipt.open0 _ _ _ _ _ _ _ _ _ _ hd).
 intros J f U V a k b j m fields;rewrite ArithmeticDevelopedDeclarationLink.declared_ren,ArithmeticBinaryConstructors.binary_rename.
 pose(M1:=rename_parameters f M). pose(lk:=and_left _ _ _ fields). pose(form0:=and_left _ _ _ (and_right _ _ _ fields)).
 rewrite ArithmeticBinaryConstructors.binary_rename in lk,form0.
 pose(model0:=original_model _ _ ltac:(lift m mm conditions_rename)).
 eapply(ArithmeticDevelopedDeclarationLink.pack J M1 _ _ _ _ (pi U V)(rn f c)).
 exact(and_intro _ _ _ lk(and_intro _ _ _ form0(ArithmeticDevelopedCertifiedShift.record J(syntax_bound M1)(syntax_table M1)Zero(rn f A)(pi U V)
    model0(ArithmeticSelectedVariableClassifier.zero_shift _ _ _ _ _ _ model0 lk)))).
Qed.

(** The classifier's paid launch is at i itself, the domain grade of
    the returned callee. The subject whose classifier is being read has
    arbitrary type C in the original extended context. *)
Lemma at_domain_from G K X S v pass bound n D A t C z ca i cb j L body rawType
 (M:=obs X)(ready:derives G(ArithmeticSelectedStampLeaves.ready X))
 (setup:derives G(ArithmeticSelectedDeclarationHead.inputs S(ArithmeticSelectedStampWitness.prefixes X)M))
 (formation:derives G(formed M n D A t C ca i cb j))(endpoint:derives G(typed M n D z A))
 (literal:derives G(Eq z(binary TLam L body)))
 (lookup:ArithmeticFusedSelectedIndexedSigned.root G X n Zero(extD D A)D A L ca)
 (scope:ArithmeticProjectedRawInput.scoped G n z)(value:raw G bound n Zero z C rawType)
 (tables:derives G(ArithmeticParallelPassBounds.ready(dst v)pass))
 (buy:ArithmeticFusedSelectedIndexedEndpoint.use_at true(ArithmeticFusedSelectedIndexedEndpoint.located Zero(extD D A)A)
   G X(ctrl(dst v)pass)n rawType i(observed K n z C rawType)):
 derives G(observed K n z C rawType).
Proof.
 pose(mm:=and_left _ _ _ ready).
 pose(norms:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A C mm(and_left _ _ _ formation)).
 pose(grades:=and_left _ _ _ (and_right _ _ _ formation)).
 pose(dom:=and_left _ _ _ grades). pose(cod:=and_right _ _ _ grades).
 pose(track:=ArithmeticSelectedDeclarationHead.introduce G S(ArithmeticSelectedStampWitness.prefixes X)M n D A ca i setup(and_left _ _ _ norms)dom).
 assert(arg:derives G(ArithmeticSourceBinderOffsets.input M n D z A ca i)).
 { apply and_intro;[exact endpoint|apply and_intro;[exact(and_intro _ _ _ (and_left _ _ _ dom)(and_left _ _ _ norms))|exact(and_right _ _ _ dom)]]. }
 eapply(ArithmeticFusedSelectedIndexedSigned.at_value_with true G X S n Zero(extD D A)D C cb z A ca i i bound(ctrl(dst v)pass)
   rawType L body ca _ ready setup(and_right _ _ _ norms)(and_left _ _ _ cod)track arg literal(zero _ _)(reflexive _ _)scope value
   (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tables)lookup).
 exact buy.
Qed.

Theorem at_domain R (included:ArithmeticDevelopedQueryInclusion.included ArithmeticFusedSelectedOperandLookup.motive R) G K X S e mid len v pass n D A t C z ca i cb j L body rawType
 (M:=obs X)(ready:derives G(ArithmeticSelectedStampLeaves.ready X))
 (setup:derives G(ArithmeticSelectedDeclarationHead.inputs S(ArithmeticSelectedStampWitness.prefixes X)M))
 (formation:derives G(formed M n D A t C ca i cb j))(endpoint:derives G(typed M n D z A))
 (literal:derives G(Eq z(binary TLam L body)))
 (lookup:ArithmeticFusedSelectedIndexedSigned.root G X n Zero(extD D A)D A L ca)
 (link:derives G(declared M n Zero(extD D A)A))
 (deadline:derives G(Le i len))
 (scope:ArithmeticProjectedRawInput.scoped G n z)(value:raw G(src mid)n Zero z C rawType)
 (window:ArithmeticProjectedSweepWindow.paid G e mid len v)(tables:derives G(ArithmeticParallelPassBounds.ready(dst v)pass))
 (nn:derives G(Le n(src mid)))(alg:ArithmeticDevelopedIndexedRead.rules_at true(ArithmeticFusedSelectedIndexedEndpoint.located Zero Zero Zero)R)
 (mk:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K)):
 derives G(observed K n z C rawType).
Proof.
 eapply(at_domain_from G K X S v pass (src mid)n D A t C z ca i cb j L body rawType ready setup formation endpoint literal lookup scope value tables).
 refine(ArithmeticDevelopedIndexedRead.read_located R included G K X e mid len v pass n Zero(extD D A)A z C rawType i _ window tables nn value deadline alg mk fund _ link).
 intros J f h y m rd;rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 exact(ArithmeticDevelopedPhysicalOperandPredecessor.pack _ _ _ _ _ _ _ _ rd).
Qed.
Lemma binder_link G P M S F n D A z L t c i (mp:derives G(conditions P))(mm:derives G(conditions M))
 (setup:derives G(headframe S F P))(sm:derives G(inc P M))(fm:derives G(inc(base F)M))
 (normal:derives G(nf P n A))(sort0:derives G(sorted P n D A c i))(operand:derives G(typed P n D z A))
 (shape:derives G(Eq z(binary TLam L t))):derives G(declared M n Zero(extD D A)A).
Proof.
 assert(nl:derives G(nf P n(binary TLam L t)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ operand)];eqs).
 assert(tl:derives G(ty P n D(binary TLam L t)A))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ operand)];eqs).
 eapply(ArithmeticLambdaClassifierComponents.choose G P n D L t A _ mp nl tl).
 intros J f B m eq;rewrite ArithmeticDevelopedDeclarationLink.declared_ren,ArithmeticBinaryConstructors.binary_rename.
 exact(link_from_head J(rename_parameters f M)(rn f n)(rn f D)(rn f A)(rn f L)B(rn f c)ltac:(lift m mm conditions_rename)
   (at_shape J(rename_parameters f P)(rename_parameters f M)(ss f S)(os f F)(rn f n)(rn f D)(rn f A)(rn f L)B(rn f c)(rn f i)
    ltac:(lift m mp conditions_rename)ltac:(lift m setup ArithmeticSelectedDeclarationHead.inputs_ren)
    ltac:(lift m sm ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift m fm ArithmeticTypedSourceTransfer.includes_rename)
    ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m sort0 ArithmeticWorkerBodyLabelledLambda.sorted_rename)eq)).
Qed.

Lemma tables_at_head G P Z (mp:derives G(conditions P))
 (go:forall J f X S F S1,mv G J f->derives J(headframe S F(rename_parameters f P))->
   derives J(inc(rename_parameters f P)(obs X))->derives J(inc(base F)(obs X))->
   derives J(ArithmeticSelectedStampLeaves.ready X)->derives J(headframe S1(ArithmeticSelectedStampWitness.prefixes X)(obs X))->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticSelectedStampPrefixSupply.supply G P Z mp).
 intros J f S F m setup offset _;pose(P1:=rename_parameters f P).
 pose(bill:=Add(ArithmeticGreedyClassifierGrades.footprint P1)(syntax_bound(base F))).
 eapply(ArithmeticSourceModelWitnesses.with_model J bill);intros H g O N T I more _ _ _ _ mm.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(M:=ArithmeticTypedModelSyntax.instance(rn g bill)O N T I).
 pose(mp1:=ltac:(lift m mp conditions_rename):derives J(conditions P1)).
 pose(sm:=ArithmeticGreedyClassifierGrades.inclusion H(rename_parameters g P1)(rn g bill)O N T I ltac:(lift more mp1 conditions_rename)mm
   (more _ (ArithmeticAdditionCancellation.extend_right J(ArithmeticGreedyClassifierGrades.footprint P1)(syntax_bound(base F))))).
 pose(F1:=os g F). pose(S1:=ss g S). pose(fg:=fun x=>g(f x)).
 pose proof(more _ setup)as setup1;rewrite ArithmeticSelectedDeclarationHead.inputs_ren,ArithmeticCapturedBetaEndpoint.model_comp in setup1.
 clearbody sm;unfold P1 in sm;rewrite ArithmeticCapturedBetaEndpoint.model_comp in sm.
 assert(fm:derives H(inc(base F1)M)).
 {pose proof(more _ offset)as o;rewrite ArithmeticSelectedDeclarationTransport.frame_ren in o.
  pose(wf:=and_left _ _ _ o). pose(low:=more _ (ArithmeticDigitBounds.extend_left J(ArithmeticGreedyClassifierGrades.footprint P1)(syntax_bound(base F)))).
  apply and_intro;[apply and_intro;[exact(ArithmeticTypingOffsetSetup.source_original _ _ wf)|exact(ArithmeticTypingOffsetSetup.source_auxiliary _ _ wf)]|
    apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mm|apply and_intro]].
  - exact(transitive _ _ _ _ low(ArithmeticTypedModelSyntax.syntax_cover H(rn g bill))).
  - exact(transitive _ _ _ _ low(ArithmeticTypedModelSyntax.normal_cover H(rn g bill))). }
 eapply(ArithmeticSelectedStampSupply.supply H M _ mm).
 intros V k S2 U R W B last Mk tables head _ _;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(X:=ArithmeticSelectedStampWitness.Settings Mk U R W B).
 pose proof(last _ setup1)as at0;rewrite ArithmeticSelectedDeclarationHead.inputs_ren,ArithmeticCapturedBetaEndpoint.model_comp in at0.
 pose proof(last _ sm)as at1;rewrite ArithmeticTypedSourceTransfer.includes_rename,ArithmeticCapturedBetaEndpoint.model_comp in at1.
 exact(go V _ X(ss k S1)(os k F1)S2(ArithmeticSourceStageSelection.compose _ _ _ _ _
   (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)last)at0 at1 ltac:(lift last fm ArithmeticTypedSourceTransfer.includes_rename)tables head).
Qed.

Local Abbreviation located := ArithmeticFusedSelectedIndexedEndpoint.located.
Local Abbreviation rules R := (ArithmeticDevelopedIndexedRead.rules_at true(located Zero Zero Zero)R).
Local Abbreviation seed := ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation included := ArithmeticDevelopedQueryInclusion.included.

Lemma copy_typed G P M n D t A (incl:derives G(inc P M))(source:derives G(typed P n D t A)):
 derives G(typed M n D t A).
Proof.
 apply and_intro.
 - exact(ArithmeticTypedSourceTransfer.auxiliary G P M ArithmeticNormalizedProgram.Typing [n;D;t;A] incl(and_left _ _ _ source)).
 - exact(ArithmeticTypedSourceTransfer.auxiliary G P M ArithmeticNormalizedProgram.Normal [n;t] incl(and_right _ _ _ source)).
Qed.

Lemma copy_formation G P M n D A t C ca i cb j
 (incl:derives G(inc P M))(source:derives G(formed P n D A t C ca i cb j)):
 derives G(formed M n D A t C ca i cb j).
Proof.
 apply and_intro.
 - exact(ArithmeticTypedSourceTransfer.auxiliary G P M ArithmeticNormalizedProgram.Normal [n;pi A C] incl(and_left _ _ _ source)).
 - apply and_intro.
   + exact(ArithmeticRankedLookupInterfaces.copy G P M n D A C ca i cb j incl(and_left _ _ _ (and_right _ _ _ source))).
   + exact(copy_typed G P M(Succ n)(extD D A)t C incl(and_right _ _ _ (and_right _ _ _ source))).
Qed.

(** Construct both declaration certificates for the new binder before
    launching the classifier at the strictly smaller domain grade. *)
Definition domain_purchase G K v pass n D A z C rawType i:=forall J f X,mv G J f->
 derives J(declared(obs X)(rn f n)Zero(extD(rn f D)(rn f A))(rn f A))->
 ArithmeticFusedSelectedIndexedEndpoint.use_at true(located Zero(extD(rn f D)(rn f A))(rn f A))
   J X(ctrl(dst(rn f v))(ArithmeticParallelPassBounds.acted f pass))(rn f n)(rn f rawType)(rn f i)
   (observed(rename_parameters f K)(rn f n)(rn f z)(rn f C)(rn f rawType)).

Theorem classifier_from G K P mid v pass n D A t C z ca i cb j L body rawType
 (mp:derives G(conditions P))(formation:derives G(formed P n D A t C ca i cb j))(endpoint:derives G(typed P n D z A))
 (literal:derives G(Eq z(binary TLam L body)))
 (scope:ArithmeticProjectedRawInput.scoped G n z)(value:raw G(src mid)n Zero z C rawType)
 (tables:derives G(ArithmeticParallelPassBounds.ready(dst v)pass))(buy:domain_purchase G K v pass n D A z C rawType i):
 derives G(observed K n z C rawType).
Proof.
 pose(norms:=ArithmeticFusedZeroHead.children G P ArithmeticBinaryConstructors.PiNode n A C mp(and_left _ _ _ formation)).
 pose(dom:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ formation)):derives G(sorted P n D A ca i)).
 pose(dom_nf:=and_left _ _ _ norms:derives G(nf P n A)).
 eapply(tables_at_head G P _ mp);intros J f X S F S1 m setup sm fm ready head.
 rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 pose(P1:=rename_parameters f P). pose(M:=obs X).
 pose proof(m _ literal)as lit;cbn[rename_formula]in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
 pose(ep:=ltac:(lift m endpoint ArithmeticFusedCompactVariableOrigin.typed_ren):derives J(typed P1(rn f n)(rn f D)(rn f z)(rn f A))).
 pose(np:=ltac:(lift m dom_nf ArithmeticHereditaryNormalSyntax.normal_rename):derives J(nf P1(rn f n)(rn f A))).
 pose(st:=ltac:(lift m dom ArithmeticWorkerBodyLabelledLambda.sorted_rename):derives J(sorted P1(rn f n)(rn f D)(rn f A)(rn f ca)(rn f i))).
 pose(mp1:=ltac:(lift m mp conditions_rename):derives J(conditions P1)).
 pose(mm:=and_left _ _ _ ready).
 pose(link:=binder_link J P1 M S F(rn f n)(rn f D)(rn f A)(rn f z)(rn f L)(rn f body)(rn f ca)(rn f i)mp1 mm setup sm fm np st ep lit).
 assert(root:ArithmeticFusedSelectedIndexedSigned.root J X(rn f n)Zero(extD(rn f D)(rn f A))(rn f D)(rn f A)(rn f L)(rn f ca)).
 {intros H g B more sh;rewrite ArithmeticBinaryConstructors.binary_rename.
  exact(at_shape H(rename_parameters g P1)(rename_parameters g M)(ss g S)(os g F) _ _ _ _ B _ _
    ltac:(lift more mp1 conditions_rename)ltac:(lift more setup ArithmeticSelectedDeclarationHead.inputs_ren)
    ltac:(lift more sm ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more fm ArithmeticTypedSourceTransfer.includes_rename)
    ltac:(lift more np ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift more st ArithmeticWorkerBodyLabelledLambda.sorted_rename)sh). }
 pose proof(m _ formation)as cf;unfold formed,ArithmeticFusedRetainedCalleeFormation.certified in cf;cbn[rename_formula]in cf.
 rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren in cf.
 pose(formedM:=copy_formation J P1 M (rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f ca)(rn f i)(rn f cb)(rn f j)sm cf).
 pose(typedM:=copy_typed J P1 M(rn f n)(rn f D)(rn f z)(rn f A) sm ep).
 eapply(at_domain_from J(rename_parameters f K)X S1(rn f v)(ArithmeticParallelPassBounds.acted f pass)(src(moved f mid))
  (rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f z)(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f L)(rn f body)(rn f rawType)
  ready head formedM typedM lit root(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scope)).
 - pose(u:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m value);rewrite ArithmeticProjectedNormalSweeps.source_ren in u;exact u.
 - pose proof(m _ tables)as u;rewrite ArithmeticParallelPassBounds.ready_rename in u;unfold dst in u;rewrite ArithmeticTermTowerBounds.iterate_rename in u;exact u.
 - exact(buy J f X m link).
Qed.

Theorem classifier R (inside:included seed R) G K P e mid len v pass n D A t C z ca i cb j L body rawType
 (mp:derives G(conditions P))(formation:derives G(formed P n D A t C ca i cb j))(endpoint:derives G(typed P n D z A))
 (literal:derives G(Eq z(binary TLam L body)))(deadline:derives G(Le i len))
 (scope:ArithmeticProjectedRawInput.scoped G n z)(value:raw G(src mid)n Zero z C rawType)
 (window:ArithmeticProjectedSweepWindow.paid G e mid len v)(tables:derives G(ArithmeticParallelPassBounds.ready(dst v)pass))
 (nn:derives G(Le n(src mid)))(alg:rules R)(mk:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K)):
 derives G(observed K n z C rawType).
Proof.
 eapply(classifier_from G K P mid v pass n D A t C z ca i cb j L body rawType mp formation endpoint literal scope value tables).
 intros J f X m link.
 eapply(ArithmeticDevelopedIndexedRead.read_located R inside J(rename_parameters f K)X _ (moved f mid)(rn f len)(rn f v)
  (ArithmeticParallelPassBounds.acted f pass)(rn f n)Zero(extD(rn f D)(rn f A))(rn f A)(rn f z)(rn f C)(rn f rawType)(rn f i)).
 - exact(ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m window).
 - pose proof(m _ tables)as u;rewrite ArithmeticParallelPassBounds.ready_rename in u;unfold dst in u;rewrite ArithmeticTermTowerBounds.iterate_rename in u;exact u.
 - pose proof(m _ nn)as u;cbn[rename_formula]in u;rewrite ArithmeticProjectedNormalSweeps.source_ren in u;exact u.
 - pose(u:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m value);rewrite ArithmeticProjectedNormalSweeps.source_ren in u;exact u.
 - exact(m _ deadline).
 - exact alg.
 - lift m mk conditions_rename.
 - lift m fund ArithmeticDevelopedCompactPackage.funded_ren.
 - intros H g h y next rd;rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
   exact(ArithmeticDevelopedPhysicalOperandPredecessor.pack _ _ _ _ _ _ _ _ rd).
 - exact link.
Qed.
(** Read the literal price from the physical callee stamp. Its allowance
    comes from the current comparison and the one remaining sweep clock. *)
Lemma mark_from_alignment G p d old s r F chart depth i j
 (frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (comparison:derives G(ArithmeticUniformSweepBetaSource.align s r))
 (reading:derives G(ArithmeticFusedOccurrenceCopyInterface.reading chart depth(binary TLam(r 2)(r 3))(r 4)i j)):
 derives G(And(Eq i(r 14))(Le i d)).
Proof.
 pose(fee:=and_left _ _ _ (ArithmeticUniformSweepBetaSource.prices G p old s d r F frame)).
 destruct frame as [models family tests time cash observer raw0 arg_scope dst_scope left right returned].
 pose(label:=and_left _ _ _ returned).
 assert(price:derives G(Eq i(r 14))).
 { eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true chart
    (binary TLam(r 2)(r 3))(r 4)depth i j);[exact reading|].
   intros J f w m fit fields.
   pose proof(m _ label)as eq0;cbn[rename_formula]in eq0;unfold ArithmeticRankedRedexProgram.binder_stamp in eq0;
    rewrite !ArithmeticCallSyntax.pair_rename in eq0.
   pose(eq1:=and_left _ _ _ (and_right _ _ _ fields)).
   pose(same:=transitivity _ _ _ _ (symmetry _ _ _ eq1) eq0).
   exact(ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ same)). }
 apply and_intro;[exact price|].
 eapply left_equality;[apply symmetry;exact(transitivity _ _ _ _ price(symmetry _ _ _ (and_left _ _ _ comparison)))|exact fee].
Qed.

Lemma at_mark G R P p q d old s r F chart depth i j
 (alg:ArithmeticUniformSweepProvenance.rules(clocked R P))(call:site G(clocked R P)p q d(app old)s(r 9))
 (edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (children:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))
 (frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (reading:derives G(ArithmeticFusedOccurrenceCopyInterface.reading chart depth(binary TLam(r 2)(r 3))(r 4)i j)):
 derives G(And(Eq i(r 14))(Le i d)).
Proof.
 exact(mark_from_alignment G p d old s r F chart depth i j frame
   (ArithmeticUniformSweepProvenance.compare _ alg _ _ _ _ _ _ _ _ call edges children frame)reading).
Qed.

(** Both bookings are outputs. The same incoming physical clock funds
    its contractum and the indexed read of its dependent classifier. *)
Lemma joint_from G K B X Z p d old s r F v b D C z h ca i cb j rawBody rawType W T
 (M:=obs X)(A:=r 2)(n:=s 1)
 (cap:derives G(Eq(s 0)(Succ d)))(frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (aligned:derives G(ArithmeticUniformSweepBetaSource.align s r))
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X Z))
 (node:derives G(ArithmeticFusedSelectedTypedMark.row X Z n D(binary TLam A(r 3))(pi A C)(r 4)))
 (model0:derives G(model W T(Succ W)))(copy:derives G(fact T(Succ W)Substitute[Zero;z;r 3;rawBody]))
 (mb:derives G(conditions B))(mm:derives G(conditions M))(mk:derives G(conditions K))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius v K))
 (small:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds M(it 1150 v)))(limit:derives G(Le(normal_bound B)(it 2352 v)))
 (syn:derives G(Le(ArithmeticPolynomialWorkerScope.capacity b)(syntax_bound M)))(aux:derives G(Le(ArithmeticFusedDomainQuotation.capacity b)(normal_bound M)))
 (nb:derives G(Le(Succ n)b))(tb:derives G(Le(r 3)b))
 (formed0:derives G(formed M n D A(r 3)C ca i cb j))(operand:derives G(read M n(r 6)h z))
 (spent:derives G(observed B n(r 6)(r 3)(r 9)))
 (purchase:derives G(Le(Succ i)(s 6))->derives G(Le i d)->derives G(observed K n z C rawType)):
 derives G(And(Le(Succ d)(s 0))(And(Le(Succ i)(s 6))(And(Le i d)(And(observed K n z(r 3)rawBody)(observed K n z C rawType))))).
Proof.
 pose(lt0:=right_equality _ _ _ _ (symmetry _ _ _ cap)(reflexive G(Succ d))).
 pose(grade0:=and_left _ _ _ (and_right _ _ _ formed0)).
 pose(reading:=ArithmeticFusedPathDeclarationNestedLambda.reading G X Z n D A(r 3)A C ca i cb j(r 4)mm chart node grade0).
 pose(fee:=mark_from_alignment G p d old s r F(ArithmeticSelectedLambdaComparison.source X)n i j frame aligned reading).
 pose(binder:=ArithmeticUniformSweepBetaSource.returned G p old s d r F frame).
 assert(old_price:derives G(Le(Succ(r 14))(s 6)))by field binder.
 pose(strict:=left_equality _ _ _ _ (successor _ _ _ (symmetry _ _ _ (and_left _ _ _ fee)))old_price).
 apply and_intro;[exact lt0|apply and_intro;[exact strict|apply and_intro;[exact(and_right _ _ _ fee)|apply and_intro]]].
 - eapply(at_residual G B M K v b n(r 6)z h(r 3)(r 9)rawBody W T mb mm mk room small limit syn aux nb tb
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ formed0)))operand spent model0 copy).
 - exact(purchase strict(and_right _ _ _ fee)).
Qed.

Theorem joint G K B X Z R P R1 (inside:included seed R1) e mid len peak pass p d old s r F
 v b D C z h ca i cb j L body rawBody rawType W T
 (M:=obs X)(A:=r 2)(n:=s 1)(q:=ctrl(dst peak)pass)(alg:ArithmeticUniformSweepProvenance.rules(clocked R P))(algorithm:rules R1)
 (call:site G(clocked R P)p q d(app old)s(r 9))(edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (children:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))(frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X Z))
 (node:derives G(ArithmeticFusedSelectedTypedMark.row X Z n D(binary TLam A(r 3))(pi A C)(r 4)))
 (window:ArithmeticProjectedSweepWindow.paid G e mid len peak)(tables:derives G(ArithmeticParallelPassBounds.ready(dst peak)pass))
 (deadline:derives G(Le d len))(nn:derives G(Le n(src mid)))
 (physical:raw G(src mid)n Zero(r 6)(r 3)(r 9))(cod:raw G(src mid)n Zero z C rawType)
 (model0:derives G(model W T(Succ W)))(copy:derives G(fact T(Succ W)Substitute[Zero;z;r 3;rawBody]))
 (mb:derives G(conditions B))(mm:derives G(conditions M))(mk:derives G(conditions K))
 (body_fund:derives G(ArithmeticDevelopedCompactPackage.funded peak B))(cod_fund:derives G(ArithmeticDevelopedCompactPackage.funded peak K))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius v K))
 (small:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds M(it 1150 v)))(limit:derives G(Le(normal_bound B)(it 2352 v)))
 (syn:derives G(Le(ArithmeticPolynomialWorkerScope.capacity b)(syntax_bound M)))(aux:derives G(Le(ArithmeticFusedDomainQuotation.capacity b)(normal_bound M)))
 (nb:derives G(Le(Succ n)b))(tb:derives G(Le(r 3)b))
 (formed0:derives G(formed M n D A(r 3)C ca i cb j))(operand:derives G(read M n(r 6)h z))(endpoint:derives G(typed M n D z A))
 (literal:derives G(Eq z(binary TLam L body)))(scope:ArithmeticProjectedRawInput.scoped G n z):
 derives G(And(Le(Succ d)(s 0))(And(Le(Succ i)(s 6))(And(Le i d)(And(observed K n z(r 3)rawBody)(observed K n z C rawType))))).
Proof.
 eapply(joint_from G K B X Z p d old s r F v b D C z h ca i cb j rawBody rawType W T
  (ArithmeticUniformSweepSite.cap call)frame(ArithmeticUniformSweepProvenance.compare _ alg _ _ _ _ _ _ _ _ call edges children frame)
  chart node model0 copy mb mm mk room small limit syn aux nb tb formed0 operand).
 - exact(and_right _ _ _ (at_firing G B R P e mid len peak pass p d old s r F alg call edges children frame window tables nn physical deadline mb body_fund)).
 - intros strict fee.
   exact(classifier R1 inside G K M e mid len peak pass n D A(r 3)C z ca i cb j L body rawType mm formed0 endpoint literal
    (transitive _ _ _ _ fee deadline)scope cod window tables nn algorithm mk cod_fund).
Qed.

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
Local Abbreviation readable := ArithmeticTypedSourceApplicationReadback.readable.

(** A client gets both exact scripts, shared endpoints and the two paid
    physical reads when it opens the pair at the original typing stamp. *)
Theorem at_pair G Q K F0 T0 R0 budget w r tick N P Dst W R S T v b parent E n D a z A t C out value ca i cb j rawBody rawType Z
 (M:=target F0 T0 R0)(res:resources G Q K M F0 T0 R0 budget w r)
 (prev:derives G(stamp Q K M F0 w r tick))(site:derives G(scene Q F0 w r n Zero E D z))(fit:derives G(Le tick(ord Q)))
 (old:derives G(occ Q tick(Succ n)E C(srt cb)))(formed0:derives G(formed M n D A t C ca i cb j))
 (endpoint:derives G(typed M n D z A))(mn:derives G(inc M N))(proper:derives G(prior M N parent))(strict:derives G(Le(Succ i)parent))
 (cash:derives G(prices P K Dst v b))(left:derives G(physical P W R b n a t out z))(right:derives G(physical P S T b n a C value z))
 (body_row:derives G(observed K n z t rawBody))(type_row:derives G(observed K n z C rawType))
 (go:forall J f h1 y d V,mv G J f->
 derives J(lower(rename_parameters f N)(slots(rn f n)(rn f D)(rn f z)(rn f A)(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j))(rn f t)(rn f rawBody)h1(rn f rawType)d)->
 derives J(ty(rename_parameters f N)(rn f n)(rn f D)y V)->
 derives J(paid(rename_parameters f Dst)(rn f v)(rn f n)(rn f a)(rn f t)(rn f out)y)->
 derives J(paid(rename_parameters f Dst)(rn f v)(rn f n)(rn f a)(rn f C)(rn f value)V)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticDevelopedPhysicalOperandPredecessor.both G K n z t C rawBody rawType Z body_row type_row).
 intros J f h1 y d V m br cr.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res).
 pose proof(m _ formed0)as cf;unfold formed,ArithmeticFusedRetainedCalleeFormation.certified in cf;
 cbn[rename_formula]in cf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren in cf.
 pose proof(m _ old)as src0;rewrite ArithmeticFusedPathDeclarationApplicationSource.occurrence_ren,ArithmeticArgumentPruning.unary_rename in src0.
 pose(done0:=ArithmeticDevelopedPhysicalOperandPredecessor.at_stamp J(rename_parameters f Q)(rename_parameters f K)(ArithmeticTypingOffsetParameters.rename_parameters f F0)(rn f T0)(rn f R0)
 (rn f budget)(rn f w)(fun k=>rn f(r k))(rn f tick)(rename_parameters f N)(rn f parent)(rn f n)(rn f E)(rn f D)(rn f z)(rn f A)(rn f t)(rn f C)
 (rn f ca)(rn f i)(rn f cb)(rn f j)(rn f rawBody)h1 y(rn f rawType)d V cfg ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)
 ltac:(lift m site ArithmeticFusedOperandScene.scene_ren)(m _ fit)src0 cf ltac:(lift m endpoint ArithmeticFusedCompactVariableOrigin.typed_ren)
 ltac:(lift m mn ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift m proper ArithmeticFusedReturnGradeInduction.prior_ren)(m _ strict)br cr).
 apply(go J f h1 y d V m(and_left _ _ _ done0)(and_right _ _ _ done0)).
 - eapply(ArithmeticDevelopedPhysicalOperandWorker.pull J(rename_parameters f P)(rename_parameters f K)(rename_parameters f Dst)(rn f W)(rn f R)
   (rn f v)(rn f b)(rn f n)(rn f a)(rn f t)(rn f out)(rn f z)y ltac:(lift m cash ArithmeticDevelopedPhysicalOperandWorker.prices_ren)
   ltac:(lift m left ArithmeticDevelopedPhysicalOperandWorker.source_row_ren)).
   eapply ArithmeticNeutralClassifierReadback.close;[exact(and_left _ _ _ br)|exact(and_right _ _ _ br)].
 - eapply(ArithmeticDevelopedPhysicalOperandWorker.pull J(rename_parameters f P)(rename_parameters f K)(rename_parameters f Dst)(rn f S)(rn f T)
   (rn f v)(rn f b)(rn f n)(rn f a)(rn f C)(rn f value)(rn f z)V ltac:(lift m cash ArithmeticDevelopedPhysicalOperandWorker.prices_ren)
   ltac:(lift m right ArithmeticDevelopedPhysicalOperandWorker.source_row_ren)).
   eapply ArithmeticNeutralClassifierReadback.close;[exact(and_left _ _ _ cr)|exact(and_right _ _ _ cr)].
Qed.

(** The observing interface for the original physical run and its advanced classifier. *)
Theorem at_observed G B Q K F0 T0 R0 budget w r tick N P Dst q v b X parent E n D a tag idx F l out label s k u x h z A C total value ca i cb j rawBody rawType Z
 (M:=target F0 T0 R0)(mb:derives G(conditions B))(res:resources G Q K M F0 T0 R0 budget w r)
 (prev:derives G(stamp Q K M F0 w r tick))(site:derives G(scene Q F0 w r n Zero E D z))(fit:derives G(Le tick(ord Q)))
 (old:derives G(occ Q tick(Succ n)E C(srt cb)))
 (formed0:derives G(formed M n D A(s 3)C ca i cb j))
 (mn:derives G(inc M N))(bridge:derives G(inc M P))(proper:derives G(prior M N parent))(strict:derives G(Le(Succ i)parent))
 (tab:derives G(ArithmeticLiftedPassConstructors.tables q))(mr:derives G(model(q 3)(q 2)(Succ(q 3))))
 (scope:ArithmeticProjectedRawInput.scoped G n a)
 (actual:derives G(ArithmeticDevelopedSelectedContractum.run(ArithmeticDevelopedSelectedContractum.fields q a tag idx)F l n out label s))
 (advanced:ArithmeticFusedSymbolicClassifierAdvance.advanced G n C(s 0)total value)
 (book:derives G(row B n k u x a h z))(endpoint:derives G(typed M n D z A))
 (source_size:derives G(Le(normal_bound B)X))(run_size:derives G(Le(q 3)X))
 (bs:derives G(Le(it 164 X)(syntax_bound P)))(bn:derives G(Le(it 164 X)(normal_bound P)))
 (cash:derives G(prices P K Dst v b))(nb:derives G(Le(Succ n)b))(tb:derives G(Le(s 3)b))(cbound:derives G(Le C b))
 (body_row:derives G(observed K n z(s 3)rawBody))(type_row:derives G(observed K n z C rawType))
 (go:forall J f h1 y d V,mv G J f->
 derives J(lower(rename_parameters f N)(slots(rn f n)(rn f D)(rn f z)(rn f A)(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j))(rn f(s 3))(rn f rawBody)h1(rn f rawType)d)->
 derives J(ty(rename_parameters f N)(rn f n)(rn f D)y V)->
 derives J(paid(rename_parameters f Dst)(rn f v)(rn f n)(rn f(s 0))(rn f(s 3))(rn f out)y)->
 derives J(paid(rename_parameters f Dst)(rn f v)(rn f n)(rn f(s 0))(rn f C)(rn f value)V)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 assert(residual:derives G(readable P n(s 0)z)).
 { eapply(ArithmeticDevelopedPhysicalOperandTransport.swept_endpoint G B P M q n a tag idx F l out label s k u x h z D A X _
     mb ltac:(field cash) tab mr scope actual book endpoint source_size run_size bs bn).
   intros J f e m small tz rd;rewrite ArithmeticTypedSourceApplicationReadback.readable_rename;eapply ArithmeticReadbackWitness.introduce;exact rd. }
 pose(norms:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A C mm(and_left _ _ _ formed0)).
 pose(body:=and_right _ _ _ (and_right _ _ _ formed0)).
 pose(transfer:=fun k t(d:derives G(nf M k t))=>ArithmeticTypedSourceTransfer.auxiliary G M P ArithmeticNormalizedProgram.Normal [k;t] bridge d).
 assert(left:derives G(physical P(q 3)(q 2)b n(s 0)(s 3)out z)).
 { unfold physical;apply and_intro;[exact nb|apply and_intro;[exact tb|apply and_intro;[exact(transfer _ _ (and_right _ _ _ body))|
   apply and_intro;[exact mr|apply and_intro;[field actual|exact residual]]]]]. }
 destruct advanced as [W R model0 sub0 region entries relation checked modelled edge sc0 sc1].
 assert(right:derives G(physical P W R b n(s 0)C value z)).
 { unfold physical;apply and_intro;[exact nb|apply and_intro;[exact cbound|apply and_intro;[exact(transfer _ _ (and_right _ _ _ norms))|
   apply and_intro;[exact model0|apply and_intro;[exact sub0|exact residual]]]]]. }

 exact(at_pair G Q K F0 T0 R0 budget w r tick N P Dst(q 3)(q 2)W R v b parent E n D(s 0)z A(s 3)C out value ca i cb j rawBody rawType Z
    res prev site fit old formed0 endpoint mn proper strict cash left right body_row type_row go).
Qed.
(** At the physical beta, take both prices from the joint purchase and spend
    them at the original stamp. Both returned reads describe the actual
    substitutions performed with the physical operand. *)
Theorem at_joint G K B X Z R P R1 (inside:included seed R1) e mid len peak pass p d old s r F
 v b D C z h ca i cb j L body rawBody rawType W T
 Q F0 T0 R0 budget w path tick N Dst cost E total value goal
 (M:=obs X)(A:=r 2)(n:=s 1)(q:=ctrl(dst peak)pass)(alg:ArithmeticUniformSweepProvenance.rules(clocked R P))(algorithm:rules R1)
 (call:site G(clocked R P)p q d(app old)s(r 9))(edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (children:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))(frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X Z))
 (node:derives G(ArithmeticFusedSelectedTypedMark.row X Z n D(binary TLam A(r 3))(pi A C)(r 4)))
 (window:ArithmeticProjectedSweepWindow.paid G e mid len peak)(tables:derives G(ArithmeticParallelPassBounds.ready(dst peak)pass))
 (deadline:derives G(Le d len))(nn:derives G(Le n(src mid)))
 (physical:raw G(src mid)n Zero(r 6)(r 3)(r 9))(cod:raw G(src mid)n Zero z C rawType)
 (model0:derives G(model W T(Succ W)))(copy:derives G(fact T(Succ W)Substitute[Zero;z;r 3;rawBody]))
 (mb:derives G(conditions B))(mm:derives G(conditions M))(mk:derives G(conditions K))
 (body_fund:derives G(ArithmeticDevelopedCompactPackage.funded peak B))(cod_fund:derives G(ArithmeticDevelopedCompactPackage.funded peak K))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius v K))
 (small:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds M(it 1150 v)))(limit:derives G(Le(normal_bound B)(it 2352 v)))
 (syn:derives G(Le(ArithmeticPolynomialWorkerScope.capacity b)(syntax_bound M)))(aux:derives G(Le(ArithmeticFusedDomainQuotation.capacity b)(normal_bound M)))
 (nb:derives G(Le(Succ n)b))(tb:derives G(Le(r 3)b))
 (formed0:derives G(formed M n D A(r 3)C ca i cb j))(operand:derives G(read M n(r 6)h z))(endpoint:derives G(typed M n D z A))
 (literal:derives G(Eq z(binary TLam L body)))(scope:ArithmeticProjectedRawInput.scoped G n z)
 (DModel:=target F0 T0 R0)(res:resources G Q K DModel F0 T0 R0 budget w path)
 (prev:derives G(stamp Q K DModel F0 w path tick))(selected:derives G(scene Q F0 w path n Zero E D z))
 (fit:derives G(Le tick(ord Q)))(original:derives G(occ Q tick(Succ n)E C(srt cb)))
 (larger:derives G(inc M DModel))(mn:derives G(inc DModel N))(prior0:derives G(prior DModel N(s 6)))
 (price:derives G(prices M K Dst cost b))(cbound:derives G(Le C b))
 (advanced:ArithmeticFusedSymbolicClassifierAdvance.advanced G n C(r 6)total value)
 (go:forall J f h1 y d1 V,mv G J f->
 derives J(lower(rename_parameters f N)(slots(rn f n)(rn f D)(rn f z)(rn f A)(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j))(rn f(r 3))(rn f rawBody)h1(rn f rawType)d1)->
 derives J(ty(rename_parameters f N)(rn f n)(rn f D)y V)->
 derives J(paid(rename_parameters f Dst)(rn f cost)(rn f n)(rn f(r 6))(rn f(r 3))(rn f(r 9))y)->
 derives J(paid(rename_parameters f Dst)(rn f cost)(rn f n)(rn f(r 6))(rn f C)(rn f value)V)->derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(result:=joint G K B X Z R P R1 inside e mid len peak pass p d old s r F v b D C z h ca i cb j L body rawBody rawType W T
   alg algorithm call edges children frame chart node window tables deadline nn physical cod model0 copy mb mm mk
   body_fund cod_fund room small limit syn aux nb tb formed0 operand endpoint literal scope).
 pose(strict:=and_left _ _ _ (and_right _ _ _ result)).
 pose(pair:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ result))).
 pose(norms:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A C mm(and_left _ _ _ formed0)).
 assert(residual:derives G(readable M n(r 6)z))by(eapply ArithmeticReadbackWitness.introduce;exact operand).
 pose(contract:=ArithmeticUniformSweepBetaSource.contract G p old s d r F frame).
 pose(checker:=ArithmeticUniformSweepBetaSource.operation_model G p old s d r F frame).
 assert(left:derives G(ArithmeticDevelopedPhysicalOperandWorker.source_row M(r 0)(r 1)b n(r 6)(r 3)(r 9)z)).
 {apply and_intro;[exact nb|apply and_intro;[exact tb|apply and_intro;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ formed0)))|
  apply and_intro;[exact checker|apply and_intro;assumption]]]]. }
 destruct advanced as [U S checker1 substituted region entries relation checked modelled edge before after].
 assert(right:derives G(ArithmeticDevelopedPhysicalOperandWorker.source_row M U S b n(r 6)C value z)).
 {apply and_intro;[exact nb|apply and_intro;[exact cbound|apply and_intro;[exact(and_right _ _ _ norms)|
  apply and_intro;[exact checker1|apply and_intro;assumption]]]]. }
 eapply(at_pair G Q K F0 T0 R0 budget w path tick N M Dst(r 0)(r 1)U S cost b(s 6)E n D(r 6)z A(r 3)C(r 9)value
   ca i cb j rawBody rawType goal res prev selected fit original).
 - exact(copy_formation G M DModel n D A(r 3)C ca i cb j larger formed0).
 - exact(copy_typed G M DModel n D z A larger endpoint).
 - exact mn.
 - exact prior0.
 - exact strict.
 - exact price.
 - exact left.
 - exact right.
 - exact(and_left _ _ _ pair).
 - exact(and_right _ _ _ pair).
 - exact go.
Qed.
End ArithmeticDevelopedPhysicalOperandJoint.
Print Assumptions ArithmeticDevelopedPhysicalOperandJoint.joint.
Print Assumptions ArithmeticDevelopedPhysicalOperandJoint.at_observed.
Print Assumptions ArithmeticDevelopedPhysicalOperandJoint.at_joint.
