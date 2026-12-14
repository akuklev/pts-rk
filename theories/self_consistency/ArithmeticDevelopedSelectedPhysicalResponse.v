(** A selected firing answers every registered source occurrence. The
    recursive case reopens the actual nested application and uses the
    two original clocks for its subjects and classifiers. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticBinderSkeletonCertified ArithmeticFusedSymbolicOffsetRoot ArithmeticDevelopedPhysicalCopyRules
 ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedRegisteredChildren ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences
 ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyHead ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypingOffsetParameters ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedPrefixedSpineFrame
 ArithmeticDevelopedPhysicalSourceClock ArithmeticDevelopedSelectedBranches ArithmeticDevelopedSelectedSameType ArithmeticDevelopedSelectedClockReturn
 ArithmeticDevelopedSelectedTypingClock ArithmeticDevelopedTypingReadClock ArithmeticDevelopedPhysicalSourceQueries ArithmeticDevelopedSelectedInputs ArithmeticFusedPathDeclarationProductRanks ArithmeticDevelopedPhysicalApplicationOrigin ArithmeticSourceModelWitnesses ArithmeticOffsetSubstitutionSetup.
Module ArithmeticDevelopedSelectedPhysicalResponse.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation app:=(binary TApp). Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation result:=ArithmeticDevelopedPhysicalCopyRules.result.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation budget:=ArithmeticDevelopedPhysicalSourceClock.budget. Local Abbreviation pending:=ArithmeticDevelopedSelectedBranches.pending.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation typeline:=ArithmeticDevelopedTypingReadClock.line.
Local Abbreviation response:=ArithmeticDevelopedPhysicalSourceQueries.response.
Section Parent.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Lemma registered fn x W l u m g h Y
 (parent:derives G(reg X Z P w address(app fn x)l u m W g h))(pref:track G p(a 4)u m n(phys s)(tag s))
 (bank:budget G(clocked R0 Pol)p d v Q)(previous:derives G(typeline Q K M F v ctrl(normal_bound Q)(normal_bound Q)))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 pose(ev0:=ev);destruct ev0 as [[auth ready root decl res paid place my0]level money ih site es kids fr align cp post lhs rhs].
 pose(pref0:=pref);destruct pref as [[start last]past].
 eapply(ArithmeticDevelopedPhysicalApplicationOrigin.registered G X Z P w I U D V C oh th address fn x W l u m g h p n(s 2)(s 3)(s 10)(s 4)(s 5)_ auth parent
  (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr)start last past).
 intros J f o uf ux mf mx more caller left child fp xp.
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev more).
 pose proof(more _ parent)as par;unfold address in par;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren,ArithmeticBinaryConstructors.binary_rename in par.
 pose proof(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ more pref0)as trail.
 unfold phys,tag in trail;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in trail.
 rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren.
 eapply(ArithmeticDevelopedSelectedTypingClock.at_source (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1 (rn f fn)(rn f x)(rn f W)o(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)ux mx(rm f Y)).
 - exact(ArithmeticDevelopedSelectedInputs.Original caller par trail child xp).
 - exact(ArithmeticDevelopedPhysicalSourceClock.later more bank).
 - lift more previous ArithmeticDevelopedTypingReadClock.line_ren.
 - lift more my ArithmeticTypedSourceTransfer.models_rename.
 - pose proof(more _ body)as b0;unfold Not in b0;cbn[rename_formula]in b0;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in b0;exact b0.
 - lift more fired ArithmeticFusedOccurrenceCopyHead.shape_ren.
Qed.
End Parent.
Section Entry.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Lemma any_entry t W l u m g h
 (parent:derives G(reg X Z P w address t l u m W g h))(pref:track G p(a 4)u m n(phys s)(tag s))
 (bank:budget G(clocked R0 Pol)p d v Q)(previous:derives G(typeline Q K M F v ctrl(normal_bound Q)(normal_bound Q)))
 (body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):derives G(result X K M a D p w s r mark W).
Proof.
 eapply(ArithmeticDevelopedPhysicalCopyRules.at_entry ev t l u m W g h parent pref).
 intros J f fn x move eq0 nested. rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren.
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev move).
 pose proof(move _ parent)as par;unfold address in par;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in par.
 pose(src:=ArithmeticDevelopedPhysicalApplicationOrigin.subject_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq0 par).
 pose(trail:=ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move pref).
 unfold phys,tag in trail;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in trail.
 pose(copy:=ev);destruct copy as [[auth ok root decl res paid place my]level money ih site es kids fr align cp post lhs rhs].
 eapply(registered (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1 fn x(rn f W)(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)(rm f M)src trail
  (ArithmeticDevelopedPhysicalSourceClock.later move bank)).
 - lift move previous ArithmeticDevelopedTypingReadClock.line_ren.
 - lift move my ArithmeticTypedSourceTransfer.models_rename.
 - pose proof(move _ body)as b0;unfold Not in b0;cbn[rename_formula]in b0;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in b0;exact b0.
 - lift move fired ArithmeticFusedOccurrenceCopyHead.shape_ren.
Qed.
End Entry.
Section Answers.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem all_entries
 (bank:budget G(clocked R0 Pol)p d v Q)(previous:derives G(typeline Q K M F v ctrl(normal_bound Q)(normal_bound Q)))
 (body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(response X Z P w K M address D p n(w 4)(w 5)(phys s)(tag s)(r 9)mark).
Proof.
 apply ArithmeticDevelopedPhysicalSourceQueries.introduce;intros J f t l u m W g h move node first last trace.
 unfold phys,tag in last,trace|-*;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in last,trace|-*.
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev move).
 eapply(any_entry (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1 t W l u m g h node _ (ArithmeticDevelopedPhysicalSourceClock.later move bank)).
 - lift move previous ArithmeticDevelopedTypingReadClock.line_ren.
 - pose proof(move _ body)as b0;unfold Not in b0;cbn[rename_formula]in b0;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in b0;exact b0.
 - lift move fired ArithmeticFusedOccurrenceCopyHead.shape_ren.
 Unshelve. exact(first,last,trace).
Qed.
End Answers.
End ArithmeticDevelopedSelectedPhysicalResponse.
Print Assumptions ArithmeticDevelopedSelectedPhysicalResponse.all_entries.
