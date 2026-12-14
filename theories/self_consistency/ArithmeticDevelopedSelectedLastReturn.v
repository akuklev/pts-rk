(** A selected beta at the last available sweep pays both subject reads
    directly from the completed right child. The operand may be any term. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ArithmeticCheckerProgram ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticHereditaryNormalSetup ArithmeticBinderSkeletonCertified ArithmeticFusedSymbolicOffsetRoot
 ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedRegisteredChildren ArithmeticSelectedStampWitness
 ArithmeticOriginalApplicationOccurrences ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyHead ArithmeticBinaryConstructors
 ArithmeticTypedSourceTransfer ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypingOffsetParameters ArithmeticFusedOccurrenceCopyPolicy
 ArithmeticDevelopedPrefixedSpineFrame ArithmeticDevelopedLastOperand ArithmeticDevelopedSelectedNormalReturn.
Module ArithmeticDevelopedSelectedLastReturn.
Import StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation app:=(binary TApp). Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation result:=ArithmeticDevelopedPhysicalCopyRules.result.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.

Section Site.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_last fn x W o l u m g h ux mx Y
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(parent:derives G(reg X Z P w address(app fn x)l u m W g h))
 (pref:track G p(a 4)u m n(phys s)(tag s))(child:derives G(reg X Z P w address x(o 12)ux mx(o 0)(o 3)(o 13)))
 (right_path:track G p(a 4)ux mx n(s 3)(s 5))
 (last:derives G(Eq d Zero))
 (dom_tree:derives G(pure(normal_bound Q)(o 0)))(cod_tree:derives G(pure(normal_bound Q)W))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 pose(ev0:=ev);destruct ev0 as [acct level money ih site es kids fr align cp post lhs rhs].
 eapply(ArithmeticDevelopedLastOperand.last G(clocked R0 Pol)p d kind s r F0 _ fr kids last).
 intros J f N move mn norm.

 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev move).
 pose proof(move _ parent)as par;unfold address in par;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren,ArithmeticBinaryConstructors.binary_rename in par.
 pose proof(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move pref)as path.
 unfold phys,tag in path;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in path.
 pose proof(move _ child)as kid;unfold address in kid;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in kid.
 pose(caller1:=ltac:(lift move caller ArithmeticOriginalApplicationOccurrences.origin_ren):derives J(orig(rx f X)(Succ(rn f n))(rn f(a 1))(rn f fn)(rn f x)(rn f W)(rr f o))).
 pose(side:=ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move right_path).
 pose proof(move _ body)as old;unfold Not in old;cbn[rename_formula]in old;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in old.
 rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren.
 exact(ArithmeticDevelopedSelectedNormalReturn.at_normal (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1 (rn f fn)(rn f x)(rn f W)(rr f o)(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)(rn f ux)(rn f mx) N(rm f Y)
  caller1 par path kid side mn norm ltac:(lift move dom_tree ArithmeticBinderSkeletonCertified.pure_rename)ltac:(lift move cod_tree ArithmeticBinderSkeletonCertified.pure_rename)
  ltac:(lift move my ArithmeticTypedSourceTransfer.models_rename)old ltac:(lift move fired ArithmeticFusedOccurrenceCopyHead.shape_ren)).
Qed.
End Site.
End ArithmeticDevelopedSelectedLastReturn.
Print Assumptions ArithmeticDevelopedSelectedLastReturn.at_last.
