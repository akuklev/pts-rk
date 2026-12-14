(** Recover the original caller and its registered right child at an actual
    nested application. Equal classifiers and pairs of application-free
    classifiers discharge the selected branch at the source's sweep clock. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticBinderSkeletonCertified ArithmeticFusedSymbolicOffsetRoot ArithmeticDevelopedPhysicalCopyRules
 ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedRegisteredChildren ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences
 ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyHead ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypingOffsetParameters ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedPrefixedSpineFrame
 ArithmeticDevelopedPhysicalSourceClock ArithmeticDevelopedSelectedBranches ArithmeticDevelopedSelectedSameType ArithmeticDevelopedSelectedClockReturn
 ArithmeticDevelopedPhysicalApplicationOrigin ArithmeticSourceModelWitnesses ArithmeticOffsetSubstitutionSetup.
Module ArithmeticDevelopedRegisteredClockReturn.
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
Section Site.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Lemma covered fn x W o l u m g h ux mx Y
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(parent:derives G(reg X Z P w address(app fn x)l u m W g h))
 (pref:track G p(a 4)u m n(phys s)(tag s))(child:derives G(reg X Z P w address x(o 12)ux mx(o 0)(o 3)(o 13)))
 (right_path:track G p(a 4)ux mx n(s 3)(s 5))
 (bank:budget G(clocked R0 Pol)p d v Q)
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(fired:derives G(shape true(r 9))):
 derives G(Or(pending Q(o 0)W(r 3))(result X K Y a D p w s r mark W)).
Proof.
 apply ArithmeticDevelopedSelectedBranches.split.
 all:intros J f move old.
 - intro same.
   pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev move).
   pose proof(move _ child)as kid;unfold address in kid;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in kid.
   pose(side:=ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move right_path).
   unfold Not in old;cbn[rename_formula]in old;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in old.
   rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren.
   eapply(ArithmeticDevelopedSelectedSameType.at_destination (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1(rn f fn)(rn f x)(rn f W)(rr f o)
     (rn f(o 12))(rn f ux)(rn f mx)(rn f(o 3))(rn f(o 13))(rm f Y));
   [lift move caller ArithmeticOriginalApplicationOccurrences.origin_ren|exact kid|exact side|exact same|
   lift move my ArithmeticTypedSourceTransfer.models_rename|exact old|lift move fired ArithmeticFusedOccurrenceCopyHead.shape_ren].
 - intros domain codomain. rewrite ArithmeticBinderSkeletonCertified.pure_rename in domain,codomain.
   pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev move).
   destruct(ArithmeticDevelopedPhysicalSourceClock.later move bank)as [tower mid len pass win bound time tab smaller].
   pose proof(move _ parent)as par;unfold address in par;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren,ArithmeticBinaryConstructors.binary_rename in par.
   pose proof(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move pref)as path.
   unfold phys,tag in path;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in path.
   pose proof(move _ child)as kid;unfold address in kid;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in kid.
   pose(side:=ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move right_path).
   unfold Not in old;cbn[rename_formula]in old;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in old.
   rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren.
   eapply(ArithmeticDevelopedSelectedClockReturn.at_clock (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1(rn f fn)(rn f x)(rn f W)(rr f o)(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)(rn f ux)(rn f mx)tower mid len pass(rm f Y));
   [lift move caller ArithmeticOriginalApplicationOccurrences.origin_ren|exact par|exact path|exact kid|exact side|exact win|exact bound|exact time|exact tab|exact smaller|
   exact domain|exact codomain|lift move my ArithmeticTypedSourceTransfer.models_rename|exact old|lift move fired ArithmeticFusedOccurrenceCopyHead.shape_ren].
Qed.
End Site.
Section Registration.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem registered fn x W l u m g h Y
 (parent:derives G(reg X Z P w address(app fn x)l u m W g h))(pref:track G p(a 4)u m n(phys s)(tag s))
 (bank:budget G(clocked R0 Pol)p d v Q)(my:derives G(ArithmeticTypedSourceTransfer.models Y))(fired:derives G(shape true(r 9)))
 (rest:forall J f o ux mx,mv G J f->derives J(orig(rx f X)(Succ(rn f n))(rn f(a 1))(rn f fn)(rn f x)(rn f W)o)->
 derives J(reg(rx f X)(rn f Z)(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)(rr f w)(addr(rn f n)(rr f a))(rn f x)(o 12)ux mx(o 0)(o 3)(o 13))->
 track J(rr f p)(rn f(a 4))ux mx(rn f n)(rn f(s 3))(rn f(s 5))->derives J(Imp(pending(rm f Q)(o 0)(rn f W)(rn f(r 3)))
 (rename_formula f(result X K Y a D p w s r mark W)))):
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
 pose(got:=covered (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1(rn f fn)(rn f x)(rn f W)o(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)ux mx(rm f Y)caller par trail child xp
  (ArithmeticDevelopedPhysicalSourceClock.later more bank)ltac:(lift more my ArithmeticTypedSourceTransfer.models_rename)ltac:(lift more fired ArithmeticFusedOccurrenceCopyHead.shape_ren)).
 pose(due:=rest J f o ux mx more caller child xp).
 eapply or_elim;[exact got| |rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren;apply here].
 eapply imp_elim;[apply under;exact due|apply here].
Qed.
End Registration.
End ArithmeticDevelopedRegisteredClockReturn.
Print Assumptions ArithmeticDevelopedRegisteredClockReturn.registered.
