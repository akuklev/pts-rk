(** Both bounded grade queries at a physical beta whose operator is signed.
    The recursive operator and operand answer at their actual sweep outputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCheckerProgram
 ArithmeticPrefixRules ArithmeticRankedGradeFunctionality ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticTreeCodes ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax
 ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticFusedOperandScene
 ArithmeticFusedOperandStamp ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandBranches ArithmeticTypingRowDescent ArithmeticRankedLookupInterfaces
 ArithmeticDevelopedRetainedQueryFiring ArithmeticDevelopedProductEndpointQuery ArithmeticDevelopedSelectedBetaQueries ArithmeticDevelopedRetainedCallerProduct
 ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedRegisteredBeta ArithmeticDevelopedCertifiedShift ArithmeticDevelopedCompactPackage ArithmeticDevelopedLowerSortReturn
 ArithmeticDevelopedFrameClassifierReturn ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedEndpointPriceQuery ArithmeticOriginalApplicationOccurrences
 ArithmeticUniformSweepSite ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply ArithmeticUniformSweepProvenance ArithmeticUniformRankedNodes
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticLiftedPassStorage ArithmeticLiftedPassBeta ArithmeticLiftedPassProgram ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyMotive
 ArithmeticDevelopedRegisteredLeafCallee ArithmeticDevelopedSelectedCallerIdentity ArithmeticDevelopedDeclarationPolicy ArithmeticDevelopedDeclarationLink ArithmeticSelectedStampLeaves ArithmeticDevelopedSourcePolicy ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRegisteredOperandCopy
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTree ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedOperandDeclarationMaps ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyInterface ArithmeticUniformLambdaView ArithmeticUniformStampObservers.
Module ArithmeticDevelopedFrameBetaQueries.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation core R P:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate P)R)R)).
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation app:=ArithmeticRankedRedexProgram.Application. Local Abbreviation cc:=ArithmeticLiftedPassBeta.coordinates.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation aligned:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation label:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation sweep:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation both:=ArithmeticDevelopedSelectedBetaQueries.both.
Local Abbreviation part:=ArithmeticUniformLambdaView.parts. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Theorem at_signed G X Z K F T R budget v ctrl k E D fn x W o U Y p q d kind s r F0 Copy mark flag R0 P
 (n:=s 1)(arg:=lam(r 2)(r 3))(b:=cc s r mark)(Q:=obs X)(M:=dst F T R)
 (res:sup G Q K M F T R budget v ctrl)(paid:derives G(stamp Q K M F v ctrl(ord Q)))
 (place:derives G(scene Q F v ctrl n k E D arg))(old:derives G(orig X(Succ n)E fn x W o))
 (outer:derives G(signed X Z n D arg U(r 4)))(weak:derives G(link k U(pi(o 0)(o 1))))
 (cash:derives G(funded v K))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M(s 6))(ms:derives G(ArithmeticRankedRedexCases.model_at(src X)))
 (where0:site G(clocked R0 P)p q d(app kind)s(r 9))(es:derives G(edges q kind s r))(kids:derives G(call(clocked R0 P)p d kind s r))
 (fr:frame G p kind s d r F0)(align:derives G(aligned s r))(cp:derives G(cert(worker p s r d)Copy mark flag))(post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (left:derives G(sweep Q(Succ n)E p n(pi(o 0)(o 1))(s 2)(s 4)(pair arg(r 4))))
 (right:derives G(both Q K Y(Succ n)E D p n k arg(o 0)(s 3)(s 5)(r 6)(r 7))):
 derives G(both Q K Y(Succ n)E D p n k arg W(binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s)(r 9)mark).
Proof.
 pose(cut:=ArithmeticOrderDeductions.right_equality G k(Add(ctrl 0)k)n(and_left _ _ _ (and_right _ _ _ place))(ArithmeticDigitBounds.extend_left G(ctrl 0)k)).
 pose(store:=ArithmeticLiftedPassInvariant.graphs G(core R0 P)p q(ArithmeticUniformSweepSite.enabled where0)).
 pose(raw:=ArithmeticDevelopedRegisteredBeta.raw_table G p q store(and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 where0)))).
 pose(marks:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ store))).
 pose(bank:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(view:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr);pose(mt:=and_left _ _ _ view).
 pose(actual:=ArithmeticDevelopedFrameClassifierReturn.observe G p q kind s d r F0 Copy mark flag R0 P where0 es kids fr cp).
 pose(guards:=ArithmeticFusedOccurrenceCopySweep.inputs G _ p d kind s r kids).
 assert(signed0:derives G(signed X Z n D arg U(label beta b))).
 {apply and_intro;[exact(and_left _ _ _ outer)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ outer)];eqs]. }
 pose(mx:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(alternatives:=ArithmeticDevelopedSelectedBetaQueries.at_signed G X Z K Y(Succ n)E D p n k arg fn x W o U k(grid p)b
  (binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s)(s 3)(s 5)mx raw marks signed0 old weak actual(and_right _ _ _ guards)right).
 assert(gr:derives G(ArithmeticRankedLookupInterfaces.grades Q(Succ n)E(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by field(and_left _ _ _ old).
 pose(cost:=ArithmeticDevelopedSweepPriceQuery.use G Q(Succ n)E p n(pi(o 0)(o 1))(s 2)(s 4)arg(r 4)(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(r 2)(r 3)
  left(eq_reflexivity _ _)(eq_reflexivity _ _)gr(and_left _ _ _ guards)).
 pose(adjusted:=ArithmeticFusedOccurrenceCopyInterfaceUse.point G(pars p)n arg(r 4)arg(label beta b)(o 3)(o 5)(eq_reflexivity _ _)(symmetry _ _ _ mt)cost).
 pose(operand:=ArithmeticDevelopedFrameClassifierReturn.change_mark _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(and_left _ _ _ align)(and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ fr))).
 assert(bound:derives G(ArithmeticDevelopedRetainedQueryFiring.firing p(grid p)b n d(s 6)(r 8)(s 10)flag(r 10)(r 11)(r 12)(r 13)(r 14)(r 15)(r 16)(o 3)(o 5))).
 { unfold ArithmeticDevelopedRetainedQueryFiring.firing. repeat first[exact bank|exact raw|exact marks|exact adjusted|exact operand|exact actual|exact(and_left _ _ _ post)|
   exact(ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ fr)|solve[apply and_intro;[apply eq_reflexivity|exact(and_right _ _ _ view)]]|apply and_intro]. }
 eapply or_elim;[exact alternatives| |apply here].
 match goal with |-derives (?H::?C) _=>pose(J:=H::C);pose(up:=fun A (a:derives G A)=>under C H _ a);pose(body:=here C H);
  pose(res1:=ArithmeticFusedOperandBranches.under_resources G H _ _ _ _ _ _ _ _ _ res)end.
 assert(prior:ArithmeticDevelopedLowerSortReturn.witness J M(s 6)).
 { destruct ih as [s0|N included out];[apply ArithmeticDevelopedLowerSortReturn.BySort;apply up;exact s0|eapply ArithmeticDevelopedLowerSortReturn.ByReturn;[apply up;exact included|apply up;exact out]]. }
 pose(query:=ArithmeticDevelopedRetainedQueryFiring.at_sweep J X Z K F T R budget v ctrl n k E D fn x W o U p(grid p)b d(s 6)(r 8)(s 10)flag(r 10)(r 11)(r 12)(r 13)(r 14)(r 15)(r 16)
  (binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s)res1(up _ paid)(up _ place)(up _ old)(up _ signed0)(up _ weak)(up _ cash)(up _ cut)prior(up _ ms)(up _ bound)body).
 apply and_intro;[exact query|].
 eapply(ArithmeticDevelopedProductEndpointQuery.from_source J X K F T R budget v ctrl n k E D arg W Y p(binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s)(r 9)mark(binary TApp fn x)
  res1(up _ paid)(up _ place)).
 - apply under;field(and_left _ _ _ old).
 - exact(ArithmeticDevelopedRetainedCallerProduct.at_caller J X Z n D(r 2)(r 3)U(r 4)k(Succ n)E fn x W o(up _ mx)(up _ outer)body(up _ old)(up _ weak)).
 - exact(up _ my).
 - exact query.
Qed.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rm:=rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Lemma scene_ext Q F v r z n k E D u (eq:forall i,r i=z i):scene Q F v r n k E D u=scene Q F v z n k E D u.
Proof.
 unfold scene;rewrite(eq 0);f_equal;f_equal;f_equal.
 - unfold ArithmeticFusedSymbolicOffsetEvidence.evidence;f_equal;apply ArithmeticFusedSymbolicOffsetEvidence.point_ext;intros i _;rewrite eq;reflexivity.
 - unfold ArithmeticFusedOperandDeclarationMaps.maps;rewrite(eq 0),(eq 1),(eq 3);reflexivity.
Qed.
Lemma scene_inst Q F v r n k E D u:
 inst u(scene(rm S Q)(rf S F)(shift_term v)(rr S r)(shift_term n)(shift_term k)(shift_term E)(shift_term D)(Var 0))=scene Q F v r n k E D u.
Proof.
 unfold inst;rewrite ArithmeticFusedOperandScene.scene_sub,parameters_inst,ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term.
 apply scene_ext;intro i;apply instantiate_shift_term.
Qed.
Lemma scene_at G Q F v r n k E D u y (same:derives G(Eq u y))(h:derives G(scene Q F v r n k E D u)):
 derives G(scene Q F v r n k E D y).
Proof.
 pose(cast:=eq_subst G u y(scene(rm S Q)(rf S F)(shift_term v)(rr S r)(shift_term n)(shift_term k)(shift_term E)(shift_term D)(Var 0))same).
 rewrite !scene_inst in cast;exact(cast h).
Qed.
Local Abbreviation ep:=ArithmeticDevelopedEndpointPriceQuery.query.
Lemma endpoint_inst Q K Y E D p n k u W t l key:
 inst u(ep(rm S Q)(rm S K)(rm S Y)(shift_term E)(shift_term D)(rr S p)(shift_term n)(shift_term k)(Var 0)
  (shift_term W)(shift_term t)(shift_term l)(shift_term key))=ep Q K Y E D p n k u W t l key.
Proof.
 unfold inst;rewrite ArithmeticDevelopedEndpointPriceQuery.query_sub,!parameters_inst,!instantiate_shift_term.
 apply ArithmeticDevelopedEndpointPriceQuery.query_ext;intro i;apply instantiate_shift_term.
Qed.
Lemma change_replacement G Q K Y N E D p n k u y W t l z mark (same:derives G(Eq u y))(old:derives G(both Q K Y N E D p n k u W t l z mark)):
 derives G(both Q K Y N E D p n k y W t l z mark).
Proof.
 apply and_intro;[exact(and_left _ _ _ old)|].
 pose(cast:=eq_subst G u y(ep(rm S Q)(rm S K)(rm S Y)(shift_term E)(shift_term D)(rr S p)(shift_term n)(shift_term k)(Var 0)
  (shift_term W)(shift_term t)(shift_term l)(shift_term(pair z mark)))same).
 rewrite !endpoint_inst in cast;exact(cast(and_right _ _ _ old)).
Qed.
Lemma variable_grade G X Z P w Q U D V C oh th p s r d kind F0
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V C oh th))(fr:frame G p kind s d r F0)
 (term0:derives G(Eq(w 5)(lam(r 2)(r 3))))(stamp0:derives G(Eq(w 6)(r 4))):
 derives G(Eq(s 6)(w 7)).
Proof.
 pose(bank:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 pose(physical:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.left _ _ _ _ _ _ _ fr))).
 pose(stored:=ArithmeticDevelopedRegisteredOperandCopy.replacement bank).
 eapply(ArithmeticRankedGradeFunctionality.unique G(pars p)(src X)d(s 1)Zero(w 3)(lam(r 2)(r 3))(r 4)(s 6)(r 5)(w 7)oh).
 - exact(and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr))).
 - exact(ArithmeticDevelopedRegisteredOperandCopy.price_model bank).
 - exact physical.
 - eapply ArithmeticFactTransport.transport;[|exact stored];eqs.
Qed.
Lemma restrict_grade G M hi lo (ih:ArithmeticDevelopedLowerSortReturn.witness G M hi)(bound:derives G(Le lo hi)):
 ArithmeticDevelopedLowerSortReturn.witness G M lo.
Proof.
 destruct ih as [past|N incl past].
 - apply ArithmeticDevelopedLowerSortReturn.BySort;exact(ArithmeticPrefixRules.restrict _ _ _ _ past bound).
 - eapply(ArithmeticDevelopedLowerSortReturn.ByReturn N incl);exact(ArithmeticPrefixRules.restrict _ _ _ _ past bound).
Defined.
Lemma at_registered_with G X Z P w Q0 U D V C oh th K F T R budget v ctrl E fn x W o Y p q d kind s r F0 Copy mark flag R0 Pol
 a0 a1 depth uf init ml (n:=s 1)(k:=w 4)(arg:=lam(r 2)(r 3))(Q:=obs X)(M:=dst F T R)
 (addr:=fun i=>nth i[Succ n;E;a0;a1;depth;uf]Zero)
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q0 U D V C oh th))(level:derives G(Eq n(w 3)))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))
 (decl:derives G(ArithmeticDevelopedDeclarationLink.declared Q(w 3)k(w 1)V))
 (old:derives G(orig X(Succ n)E fn x W o))
 (reg:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w addr fn(o 10)init ml(pi(o 0)(o 1))(o 9)(o 11)))
 (first:ArithmeticDevelopedOffsetInduction.bounds G p depth init ml)(last:ArithmeticDevelopedOffsetInduction.bounds G p n(s 2)(s 4))
 (past:derives G(ArithmeticDevelopedOffsetPrefix.path p(ArithmeticFusedOccurrenceCopyTree.key depth init ml)(ArithmeticFusedOccurrenceCopyTree.key n(s 2)(s 4))))
 (leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false fn)))
 (res:sup G Q K M F T R budget v ctrl)(paid:derives G(stamp Q K M F v ctrl(ord Q)))
 (place:derives G(scene Q F v ctrl n k E D(w 5)))(cash:derives G(funded v K))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (prior:derives G(Eq(s 6)(w 7))->ArithmeticDevelopedLowerSortReturn.witness G M(s 6))
 (where0:site G(clocked R0 Pol)p q d(app kind)s(r 9))(es:derives G(edges q kind s r))(kids:derives G(call(clocked R0 Pol)p d kind s r))
 (fr:frame G p kind s d r F0)(align:derives G(aligned s r))(cp:derives G(cert(worker p s r d)Copy mark flag))(post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (left:derives G(sweep Q(Succ n)E p n(pi(o 0)(o 1))(s 2)(s 4)(pair arg(r 4))))
 (right:derives G(both Q K Y(Succ n)E D p n k(w 5)(o 0)(s 3)(s 5)(r 6)(r 7))):
 derives G(both Q K Y(Succ n)E D p n k(w 5)W(binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s)(r 9)mark).
Proof.
 pose(store:=ArithmeticLiftedPassInvariant.graphs G(core R0 Pol)p q(ArithmeticUniformSweepSite.enabled where0)).
 pose(tables:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store))).
 pose(edge:=and_left _ _ _ (ArithmeticLiftedPassEdges.children G(core R0 Pol)p d(app kind)s _ _ _ _ _ _ kids)).
 pose(origin:=ArithmeticDevelopedRegisteredLeafCallee.at_sweep_origin G X Z P w Q0 U D V C oh th addr p n fn x W o init ml(s 2)(s 4)(grid p)arg(r 4)(r 2)(r 3)
 auth level old reg first last past leaf tables edge(eq_reflexivity _ _)).
 pose(same:=and_left _ _ _ (and_right _ _ _ origin)).
 pose(actual_grade:=variable_grade G X Z P w Q0 U D V C oh th p s r d kind F0 auth fr same(and_right _ _ _ (and_right _ _ _ origin))).
 pose(ih:=prior actual_grade).
 pose(law:=ArithmeticDevelopedDeclarationPolicy.purchase G X w V ready root decl).
 pose(sh:=ArithmeticDevelopedSelectedCallerIdentity.registered_shift G X Z P w Q0 U D V C oh th addr p n fn x W o init ml(s 2)(s 4)(grid p)arg(r 4)(r 2)(r 3)
 auth law level old reg first last past leaf tables edge(eq_reflexivity _ _)).
 pose(bank:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 eapply(change_replacement G Q K Y(Succ n)E D p n k arg(w 5));[apply symmetry;exact same|].
 eapply(at_signed G X Z K F T R budget v ctrl k E D fn x W o V Y p q d kind s r F0 Copy mark flag R0 Pol res paid
  (scene_at _ _ _ _ _ _ _ _ _ _ _ same place)old(and_left _ _ _ origin)sh cash my ih(ArithmeticDevelopedRegisteredOperandCopy.price_model bank)
  where0 es kids fr align cp post left).
 exact(change_replacement _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ same right).
Qed.
Theorem at_registered G X Z P w Q0 U D V C oh th K F T R budget v ctrl E fn x W o Y p q d kind s r F0 Copy mark flag R0 Pol
 a0 a1 depth uf init ml (n:=s 1)(k:=w 4)(arg:=lam(r 2)(r 3))(Q:=obs X)(M:=dst F T R)
 (addr:=fun i=>nth i[Succ n;E;a0;a1;depth;uf]Zero)
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q0 U D V C oh th))(level:derives G(Eq n(w 3)))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))
 (decl:derives G(ArithmeticDevelopedDeclarationLink.declared Q(w 3)k(w 1)V))
 (old:derives G(orig X(Succ n)E fn x W o))
 (reg:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w addr fn(o 10)init ml(pi(o 0)(o 1))(o 9)(o 11)))
 (first:ArithmeticDevelopedOffsetInduction.bounds G p depth init ml)(last:ArithmeticDevelopedOffsetInduction.bounds G p n(s 2)(s 4))
 (past:derives G(ArithmeticDevelopedOffsetPrefix.path p(ArithmeticFusedOccurrenceCopyTree.key depth init ml)(ArithmeticFusedOccurrenceCopyTree.key n(s 2)(s 4))))
 (leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false fn)))
 (res:sup G Q K M F T R budget v ctrl)(paid:derives G(stamp Q K M F v ctrl(ord Q)))
 (place:derives G(scene Q F v ctrl n k E D(w 5)))(cash:derives G(funded v K))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M(s 6))
 (where0:site G(clocked R0 Pol)p q d(app kind)s(r 9))(es:derives G(edges q kind s r))(kids:derives G(call(clocked R0 Pol)p d kind s r))
 (fr:frame G p kind s d r F0)(align:derives G(aligned s r))(cp:derives G(cert(worker p s r d)Copy mark flag))(post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (left:derives G(sweep Q(Succ n)E p n(pi(o 0)(o 1))(s 2)(s 4)(pair arg(r 4))))
 (right:derives G(both Q K Y(Succ n)E D p n k(w 5)(o 0)(s 3)(s 5)(r 6)(r 7))):
 derives G(both Q K Y(Succ n)E D p n k(w 5)W(binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s)(r 9)mark).
Proof. exact(at_registered_with G X Z P w Q0 U D V C oh th K F T R budget v ctrl E fn x W o Y p q d kind s r F0 Copy mark flag R0 Pol a0 a1 depth uf init ml auth level ready root decl old reg first last past leaf res paid place cash my (fun _=>ih)where0 es kids fr align cp post left right). Qed.
Theorem at_original_grade G X Z P w Q0 U D V C oh th K F T R budget v ctrl E fn x W o Y p q d kind s r F0 Copy mark flag R0 Pol
 a0 a1 depth uf init ml (n:=s 1)(k:=w 4)(arg:=lam(r 2)(r 3))(Q:=obs X)(M:=dst F T R)
 (addr:=fun i=>nth i[Succ n;E;a0;a1;depth;uf]Zero)
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q0 U D V C oh th))(level:derives G(Eq n(w 3)))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))
 (decl:derives G(ArithmeticDevelopedDeclarationLink.declared Q(w 3)k(w 1)V))
 (old:derives G(orig X(Succ n)E fn x W o))
 (reg:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w addr fn(o 10)init ml(pi(o 0)(o 1))(o 9)(o 11)))
 (first:ArithmeticDevelopedOffsetInduction.bounds G p depth init ml)(last:ArithmeticDevelopedOffsetInduction.bounds G p n(s 2)(s 4))
 (past:derives G(ArithmeticDevelopedOffsetPrefix.path p(ArithmeticFusedOccurrenceCopyTree.key depth init ml)(ArithmeticFusedOccurrenceCopyTree.key n(s 2)(s 4))))
 (leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false fn)))
 (res:sup G Q K M F T R budget v ctrl)(paid:derives G(stamp Q K M F v ctrl(ord Q)))
 (place:derives G(scene Q F v ctrl n k E D(w 5)))(cash:derives G(funded v K))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M(w 7))
 (where0:site G(clocked R0 Pol)p q d(app kind)s(r 9))(es:derives G(edges q kind s r))(kids:derives G(call(clocked R0 Pol)p d kind s r))
 (fr:frame G p kind s d r F0)(align:derives G(aligned s r))(cp:derives G(cert(worker p s r d)Copy mark flag))(post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (left:derives G(sweep Q(Succ n)E p n(pi(o 0)(o 1))(s 2)(s 4)(pair arg(r 4))))
 (right:derives G(both Q K Y(Succ n)E D p n k(w 5)(o 0)(s 3)(s 5)(r 6)(r 7))):
 derives G(both Q K Y(Succ n)E D p n k(w 5)W(binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s)(r 9)mark).
Proof.
 eapply(at_registered_with G X Z P w Q0 U D V C oh th K F T R budget v ctrl E fn x W o Y p q d kind s r F0 Copy mark flag R0 Pol a0 a1 depth uf init ml auth level ready root decl old reg first last past leaf res paid place cash my);[|exact where0|exact es|exact kids|exact fr|exact align|exact cp|exact post|exact left|exact right].
 intro eq0;eapply(restrict_grade G M(w 7)(s 6)ih);eapply ArithmeticOrderDeductions.right_equality;[exact eq0|apply ArithmeticOrderDeductions.reflexive].
Qed.
End ArithmeticDevelopedFrameBetaQueries.
Print Assumptions ArithmeticDevelopedFrameBetaQueries.at_signed.
Print Assumptions ArithmeticDevelopedFrameBetaQueries.at_registered.
Print Assumptions ArithmeticDevelopedFrameBetaQueries.at_original_grade.
