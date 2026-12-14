(** The actual operator child answers the caller before the beta worker is
    run. The operand grade comes from its own registered source copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticFusedSelectedIndexedQuery
 ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedPathStart ArithmeticFusedSymbolicGuardedCopyGrade
 ArithmeticSelectedStampProgram ArithmeticSelectedStampStorage ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison
 ArithmeticDevelopedPhysicalFiringSource ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedPhysicalApplicationOrigin ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedPhysicalSourceQueries
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedRootOperand ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedFiringDecrease ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedPrefixedSpineFrame
 ArithmeticFusedOccurrenceCopySweepCode ArithmeticDevelopedSweepPriceQuery ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyPolicy
 ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticRankedLookupInterfaces
 ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticLiftedPassEdges
 ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticOriginalApplicationOccurrences ArithmeticOffsetSubstitutionSetup
 ArithmeticHereditaryNormalSetup ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPhysicalComparison.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation auth:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rank:=ArithmeticRankedRedexCases.entry.
Local Abbreviation evt:=ArithmeticUniformSweepSite.site. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation aligned:=ArithmeticUniformSweepBetaSource.align. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation address:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation mon:=ArithmeticDevelopedPhysicalQueryMotive.monitor.
Local Abbreviation base:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation req:=ArithmeticDevelopedPhysicalSourceQueries.response.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Theorem at_depth G X Z P w I U D V C oh th (a:fs) t T l u b g h p n physical mark d price flag
 (grant:derives G(auth X Z P w I U D V C oh th))(level:derives G(Eq n(w 3)))
 (node:derives G(reg X Z P w a t l u b T g h))(table:derives G(ArithmeticRankedRedexCases.model_at(pars p)))
 (prefix:track G p(a 4)u b n physical mark)(row:derives G(rank(pars p)d n physical mark price flag)):
 derives G(Eq g price).
Proof.
 pose(iv:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ grant).
 destruct prefix as [[first last]past].
 pose(real:=ArithmeticDevelopedRootOperand.at_entry G X Z P w p a t T l u b g h n physical mark
 ltac:(exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ grant)))))level node first last past).
 pose(cp:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ real))).
 pose(pos:=and_right _ _ _ (and_left _ _ _ node)).
 pose(sel:=and_left _ _ _ (and_right _ _ _ pos)).
 eapply(ArithmeticFusedSymbolicGuardedCopyGrade.copy G(src X)Zero(a 0)t l g h(src X)Zero(w 3)(w 5)(w 6)(w 7)oh(pars p)d n physical mark price flag
 (box w)(w 4)(ArithmeticSelectedStampStorage.size(obs X))(ArithmeticSelectedStampWitness.selections X)(ArithmeticHereditaryNormalSetup.syntax_bound(obs X))
 (ArithmeticHereditaryNormalSetup.syntax_table(obs X))(a 0)).
 - exact(ArithmeticDevelopedRegisteredOperandCopy.price_model iv).
 - field(and_right _ _ _ node).
 - exact(ArithmeticDevelopedRegisteredOperandCopy.price_model iv).
 - exact(ArithmeticDevelopedRegisteredOperandCopy.replacement iv).
 - exact table.
 - exact row.
 - exact(ArithmeticDevelopedRegisteredOperandCopy.copies iv).
 - exact cp.
 - exact(ArithmeticDevelopedRegisteredOperandCopy.syntax iv).
 - exact(ArithmeticDevelopedRegisteredOperandCopy.guards iv).
 - unfold ArithmeticSelectedStampProgram.selected in sel|-*;unfold ArithmeticSelectedStampStorage.sel,ArithmeticSelectedStampProgram.selected in sel.
   eapply ArithmeticFactTransport.transport;[|exact sel];repeat first[split|exact tt|apply eq_reflexivity|exact(and_left _ _ _ (and_right _ _ _ real))].
Qed.
Theorem compare G X Z P w K Y (a:fs) D I U V C oh th fn x T l u b g h p q d kind s r F R0 Pol
 (n:=s 1)(bank:=base R0 Pol)
 (grant:derives G(auth X Z P w I U D V C oh th))(level:derives G(Eq n(w 3)))
 (node:derives G(reg X Z P w(address n a)(app fn x)l u b T g h))(prefix:track G p(a 4)u b n(phys s)(tag s))
 (site:evt G bank p q d(ArithmeticRankedRedexProgram.Application kind)s(r 9))(kids:derives G(call bank p d kind s r))
 (fr:frame G p kind s d r F)
 (left:derives G(req X Z P w K Y(address n a)D p n(w 4)(w 5)(s 2)(s 4)(lam(r 2)(r 3))(r 4))):
 derives G(aligned s r).
Proof.
 pose(md:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(guard:=and_left _ _ _ (ArithmeticFusedOccurrenceCopySweep.inputs G _ p d kind s r kids)).
 destruct prefix as [[first last]past].
 eapply(ArithmeticDevelopedPhysicalApplicationOrigin.registered_grade G X Z P w I U D V C oh th(address n a)fn x T l u b g h p n(s 2)(s 3)(s 10)(s 4)(s 5)_ grant node md first last past).
 intros J f o uf ux mf mx move root caller lf rt ftrack xtrack.
 pose(s1:=rr f s);pose(r1:=rr f r);pose(p1:=rr f p);pose(Y1:=rx f X).
 pose(site1:=ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ move site).
 pose(fr1:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ move fr).
 pose(tables:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr1).
 pose(arg:=at_depth J Y1(rn f Z)(rp f P)(rr f w)(rn f I)(rn f U)(rn f D)(rn f V)(rn f C)(rn f oh)(rn f th)(rr f(address n a))(rn f x)(o 0)(o 12)ux mx(o 3)(o 13)p1(s1 1)(s1 3)(s1 5)(s1 0)(s1 7)(s1 8)
 ltac:(lift move grant ArithmeticDevelopedFiringDecrease.facts_ren)(move _ level)rt ltac:(field tables)xtrack(snd(ArithmeticUniformSweepSite.checked site1))).
 pose proof(move _ left)as query;rewrite ArithmeticDevelopedPhysicalSourceQueries.response_ren,ArithmeticBinaryConstructors.binary_rename in query.
 destruct ftrack as [[fstart fend]fpath].
 pose(answer:=ArithmeticDevelopedPhysicalSourceQueries.use _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ query lf fstart fend fpath).
 pose(grade:=ArithmeticDevelopedSweepPriceQuery.use J(obs Y1)(Succ(s1 1))(rn f(a 1))p1(s1 1)(pi(o 0)(o 1))(s1 2)(s1 4)(lam(r1 2)(r1 3))(r1 4)
 (o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(r1 2)(r1 3)(and_left _ _ _ answer)(eq_reflexivity _ _)(eq_reflexivity _ _)ltac:(field(and_left _ _ _ caller))
 ltac:(pose proof(move _ guard)as k;rewrite ArithmeticFusedOccurrenceCopySweepCode.keeps_ren,ArithmeticBinaryConstructors.binary_rename in k;exact k)).
 pose(components:=ArithmeticFusedOccurrenceCopyInterfaceUse.finish J p1(s1 1)(r1 2)(r1 3)(r1 4)(o 3)(o 5)(rn f d)(s1 1)(s1 6)(r1 10)(r1 11)(r1 12)(r1 13)(r1 14)(r1 15)(r1 16)tables grade
 (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr1)).
 apply and_intro;eapply transitivity;[apply symmetry;exact arg|exact(and_left _ _ _ components)|exact root|exact(and_right _ _ _ components)].
Qed.
Theorem from_source G X Z P w K Y (a:fs) D I U V C oh th t T l u b g h p q d kind s r F R0 Pol
 (n:=s 1)(bank:=base R0 Pol)
 (grant:derives G(auth X Z P w I U D V C oh th))(level:derives G(Eq n(w 3)))
 (node:derives G(reg X Z P w(address n a)t l u b T g h))(prefix:track G p(a 4)u b n(phys s)(tag s))
 (site:evt G bank p q d(ArithmeticRankedRedexProgram.Application kind)s(r 9))(kids:derives G(call bank p d kind s r))
 (fr:frame G p kind s d r F)
 (left:derives G(req X Z P w K Y(address n a)D p n(w 4)(w 5)(s 2)(s 4)(lam(r 2)(r 3))(r 4))):
 derives G(aligned s r).
Proof.
 pose(store:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled site)).
 pose(raw:=ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ kids).
 pose(actual:=ArithmeticDevelopedPhysicalFiringSource.at_depth G X Z P w I U D V C oh th(address n a)t T l u b g h p n(s 2)(s 3)(s 10)(s 4)(s 5)(ArithmeticLiftedPassStorage.fields p)(r 2)(r 3)(r 4)
 grant level node prefix(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store)))(and_left _ _ _ raw)).
 eapply(ArithmeticDevelopedRegisteredLeaf.split_head G false t _ actual);intros J f fn x move source.
 pose proof(move _ node)as registered;unfold reg in registered;rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren in registered.
 pose(original:=ArithmeticDevelopedPhysicalApplicationOrigin.subject_at J(rx f X)(rn f Z)(rp f P)(rr f w)(address(rn f n)(rr f a))(rn f t)(app fn x)(rn f l)(rn f u)(rn f b)(rn f T)(rn f g)(rn f h)source registered).
 pose proof(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move prefix)as path0.
 unfold phys,tag in path0;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in path0.
 pose proof(move _ left)as receipt;rewrite ArithmeticDevelopedPhysicalSourceQueries.response_ren,ArithmeticBinaryConstructors.binary_rename in receipt.
 rewrite(ArithmeticDevelopedPhysicalSourceQueries.response_ext _ _ _ (rr f w)(rr f w) _ _ (rr f(address n a))(address(rn f n)(rr f a)) _ _ _ _ _ _ _ _ _ _ ltac:(reflexivity) ltac:(intros [|i];reflexivity) ltac:(reflexivity))in receipt.
 eapply(compare J(rx f X)(rn f Z)(rp f P)(rr f w)(ArithmeticHereditaryNormalSetup.rename_parameters f K)(ArithmeticHereditaryNormalSetup.rename_parameters f Y)(rr f a)(rn f D)(rn f I)(rn f U)(rn f V)(rn f C)(rn f oh)(rn f th)
 fn x(rn f T)(rn f l)(rn f u)(rn f b)(rn f g)(rn f h)(rr f p)(rr f q)(rn f d)kind(rr f s)(rr f r)(rp f F)R0 Pol).
 - lift move grant ArithmeticDevelopedFiringDecrease.facts_ren.
 - exact(move _ level).
 - exact original.
 - exact path0.
 - exact(ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ move site).
 - lift move kids ArithmeticLiftedPassEdges.call_ren.
 - exact(ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ move fr).
 - exact receipt.
Qed.
Theorem at_registered G X0 Z0 P0 w0 K0 Y0 a0 D0 I U V C oh th t T l u b g h p q d kind s r F R0 Pol
 (e:=ArithmeticFusedSelectedQueryPolicy.env p)(X:=ArithmeticSelectedStampWitness.sub e X0)(Z:=subst_term e Z0)
 (P:=ArithmeticOffsetSubstitutionSetup.subst_parameters e P0)(w:=ss e w0)(a:=ss e a0)(D:=subst_term e D0)(n:=s 1)
 (bank:=base R0 Pol)(A:=mon bank X0 Z0 P0 w0 K0 Y0 a0 D0(w0 3)(w0 4)(w0 5))
 (grant:derives G(auth X Z P w I U D V C oh th))(level:derives G(Eq n(w 3)))
 (node:derives G(reg X Z P w(address n a)t l u b T g h))(prefix:track G p(a 4)u b n(phys s)(tag s))
 (site:evt G A p q d(ArithmeticRankedRedexProgram.Application kind)s(r 9))(kids:derives G(call A p d kind s r))
 (fr:frame G p kind s d r F):derives G(aligned s r).
Proof.
 pose(site0:=ArithmeticDevelopedPhysicalQueryMotive.base_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site).
 pose(rec:=ArithmeticDevelopedPhysicalQueryMotive.base_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kids).
 pose(edge:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ kids))).
 pose(q0:=ArithmeticDevelopedPhysicalQueryMotive.read_edge G bank X0 Z0 P0 w0 K0 Y0 a0 D0(w0 3)(w0 4)(w0 5)p n(s 2)(s 4)(s 6)_ (lam(r 2)(r 3))(r 4)(r 5)edge).
 exact(from_source G X Z P w _ _ a D I U V C oh th t T l u b g h p q d kind s r F R0 Pol grant level node prefix site0 rec fr(imp_elim _ _ _ q0 level)).
Qed.
End ArithmeticDevelopedPhysicalComparison.
Print Assumptions ArithmeticDevelopedPhysicalComparison.at_registered.
