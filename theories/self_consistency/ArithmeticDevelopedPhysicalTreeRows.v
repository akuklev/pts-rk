(** Purchase application-free classifier and operand reads using the original
    physical site's compact budget and its captured declaration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationProductRanks ArithmeticDevelopedRegisteredTyping
 ArithmeticDevelopedCompactPackage ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticFactTransport
 ArithmeticFusedBinderClassifierRows ArithmeticBinderSkeletonCertified ArithmeticDevelopedNeutralRows ArithmeticCapturedBinderRows
 ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticRankedOccurrenceInduction ArithmeticDevelopedPrefixedSpineFrame
 ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedPhysicalStructuralRules ArithmeticDevelopedDeclaredComponentGrades
 ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedSelectedFiringRows ArithmeticDevelopedRegisteredChildren ArithmeticSelectedStampWitness
 ArithmeticOriginalApplicationOccurrences ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyHead ArithmeticCallSyntax ArithmeticTreeCodes
 ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticDevelopedSelectedBetaQueries ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedEndpointPriceQuery.
Module ArithmeticDevelopedPhysicalTreeRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure. Local Abbreviation offer:=ArithmeticDevelopedNeutralRows.output.
Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation srt:=(unary TSort). Local Abbreviation app:=(binary TApp). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation result:=ArithmeticDevelopedPhysicalCopyRules.result.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma read_tree G Q K F T R b v r n k E D arg V D0 t W goal
 (M:=dst F T R)(res:sup G Q K M F T R b v r)(cash:derives G(funded v K))(place:derives G(scene Q F v r n k E D arg))
 (replacement:derives G(ty Q n D0 arg V))(typed:derives G(ty Q(Succ n)E t W))(normal:derives G(nf M(Succ n)t))
 (tree:derives G(pure(normal_bound Q)t))(go:offer G K n k arg t goal):derives G goal.
Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res).
 pose(bound:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(nn:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 replacement).
 pose(uu:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 replacement).
 pose(tt0:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed).
 assert(argnf:derives G(nf M n arg)).
 { eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ place)))|].
   intros J f A move loc;rewrite ArithmeticHereditaryNormalSyntax.normal_rename;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ loc))). }
 eapply(ArithmeticFusedBinderClassifierRows.fixed G K M M(normal_bound Q)v n k arg t goal mk mm mm argnf normal tt0 tree
  (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ place)))).
 - exact(ArithmeticOrderDeductions.transitive _ _ _ _ nn bound).
 - exact(ArithmeticOrderDeductions.transitive _ _ _ _ uu bound).
 - exact(ArithmeticOrderDeductions.transitive _ _ _ _ tt0 bound).
 - eapply ArithmeticOrderDeductions.transitive;[apply(ArithmeticTermTowerBounds.height_monotone 306 850);lia|exact(and_left _ _ _ cash)].
 - eapply ArithmeticOrderDeductions.transitive;[apply(ArithmeticTermTowerBounds.height_monotone 306 850);lia|exact(and_right _ _ _ cash)].
 - exact go.
Qed.
Section AtSite.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Lemma at_term t W goal (typed:derives G(ty Q(Succ n)(a 1)t W))(normal:derives G(nf M(Succ n)t))
 (tree:derives G(pure(normal_bound Q)t))(go:offer G K n(w 4)(w 5)t goal):derives G goal.
Proof.
 destruct ev as [[auth ready root decl res paid place my]level money ih site es kids fr align cp post lhs rhs].
 pose(rep:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ auth)).
 assert(rep0:derives G(ty Q n D(w 5)V))by(eapply ArithmeticFactTransport.transport;[|exact rep];repeat first[split|apply eq_reflexivity|apply symmetry;exact level|exact tt]).
 exact(read_tree G Q K F T R b v ctrl n(w 4)(a 1)D(w 5)V D t W goal res money
  (ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place)rep0 typed normal tree go).
Qed.
Lemma at_classifier fn W code goal (typed:derives G(ty Q(Succ n)(a 1)fn W))(sorted:derives G(ty Q(Succ n)(a 1)W(srt code)))
 (tree:derives G(pure(normal_bound Q)W))(go:offer G K n(w 4)(w 5)W goal):derives G goal.
Proof.
 pose(ev0:=ev);destruct ev0 as [[_ _ _ _ res _ _ _] level money ih site es kids fr align cp post lhs rhs].
 exact(at_term W(srt code)goal sorted(ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res typed)tree go).
Qed.
End AtSite.
Section AtReturn.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_classifiers fn x W o l u m g h ux mx pa hp value ax hx argval Y
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(parent:derives G(reg X Z P w address(app fn x)l u m W g h))
 (pref:track G p(a 4)u m n(phys s)(tag s))(child:derives G(reg X Z P w address x(o 12)ux mx(o 0)(o 3)(o 13)))
 (right_path:track G p(a 4)ux mx n(s 3)(s 5))
 (subject:derives G(row K n(w 4)(w 5)(app fn x)pa hp value))(arg:derives G(row K n(w 4)(w 5)x ax hx argval))
 (dom_tree:derives G(pure(normal_bound Q)(o 0)))(cod_tree:derives G(pure(normal_bound Q)W))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 pose(data:=and_left _ _ _ (and_right _ _ _ caller)).
 eapply(at_classifier ev (app fn x)W(o 4)_ ltac:(field(and_left _ _ _ caller))ltac:(field data)cod_tree).
 intros J f B dB move cRead.
 pose(ev1:=ltac:(eapply ArithmeticDevelopedPhysicalCopyRules.later;[exact ev|exact move]):event J(rx f X)(rn f Z)(rp f P)(rr f w)(rm f K)(rm f M)(rr f a)(rn f D)(rn f I)(rn f U)(rn f V)(rn f C)(rn f oh)(rn f th)(rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f ctrl)(rr f p)(rr f q)(rn f d)kind(rr f s)(rr f r)(rp f F0)(rn f Copy)(rn f mark)(rn f flag)R0 Pol).
 pose proof(move _ caller)as orig1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in orig1.
 pose(data1:=and_left _ _ _ (and_right _ _ _ orig1)).
 pose(recv:=@at_classifier).
 eapply(recv J(rx f X)(rn f Z)(rp f P)(rr f w)(rm f K)(rr f a)(rn f D)(rn f I)(rn f U)(rn f V)(rn f C)(rn f oh)(rn f th)
   (rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f ctrl)(rr f p)(rr f q)(rn f d)kind(rr f s)(rr f r)(rp f F0)(rn f Copy)(rn f mark)(rn f flag)R0 Pol ev1
   (rn f x)(rn f(o 0))(rn f(o 2))_ ltac:(field(and_left _ _ _ orig1))ltac:(field data1)ltac:(lift move dom_tree ArithmeticBinderSkeletonCertified.pure_rename)).
 intros L j A dA more dRead.
 pose(z:=fun i=>j(f i));pose(all0:=ArithmeticRankedOccurrenceInduction.compose G J L f j move more).
 rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticDevelopedPhysicalCopyRules.result_ren.
 pose(e2:=ltac:(eapply ArithmeticDevelopedPhysicalCopyRules.later;[exact ev|exact all0]):event L(rx z X)(rn z Z)(rp z P)(rr z w)(rm z K)(rm z M)(rr z a)(rn z D)(rn z I)(rn z U)(rn z V)(rn z C)(rn z oh)(rn z th)(rf z F)(rn z T)(rn z R)(rn z b)(rn z v)(rr z ctrl)(rr z p)(rr z q)(rn z d)kind(rr z s)(rr z r)(rp z F0)(rn z Copy)(rn z mark)(rn z flag)R0 Pol).
 pose proof(more _ cRead)as cod;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in cod.
 unfold ArithmeticSuperdevelopmentSubstitutionInduction.ren in dRead;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in dRead.
 pose proof(all0 _ parent)as par;unfold address in par;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren,ArithmeticBinaryConstructors.binary_rename in par.
 pose proof(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ all0 pref)as trail.
 unfold phys,tag in trail;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in trail.
 pose proof(all0 _ subject)as pr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in pr.
 refine(ArithmeticDevelopedSelectedFiringRows.at_selected (F:=rf z F)(T:=rn z T)(R:=rn z R) e2 (rn z fn)(rn z x)(rn z W)(rr z o)(rn z l)(rn z u)(rn z m)(rn z g)(rn z h)
   (rn z ux)(rn z mx)(rn z pa)(rn z hp)(rn z value)(rn z ax)(rn z hx)(rn z argval)A dA A(rn j B)(rn j dB)(rn j B)(rm z Y)
   _ par trail _ _ pr _ dRead cod _ _ _).
 - lift all0 caller ArithmeticOriginalApplicationOccurrences.origin_ren.
 - pose proof(all0 _ child)as kid;unfold address in kid;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in kid;exact kid.
 - exact(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ all0 right_path).
 - lift all0 arg ArithmeticCapturedBinderRows.row_ren.
 - lift all0 my ArithmeticTypedSourceTransfer.models_rename.
 - pose proof(all0 _ body)as old;unfold Not in old;cbn[rename_formula]in old;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in old;exact old.
 - lift all0 fired ArithmeticFusedOccurrenceCopyHead.shape_ren.
Qed.
End AtReturn.
End ArithmeticDevelopedPhysicalTreeRows.
Print Assumptions ArithmeticDevelopedPhysicalTreeRows.at_classifier.
Print Assumptions ArithmeticDevelopedPhysicalTreeRows.at_classifiers.
