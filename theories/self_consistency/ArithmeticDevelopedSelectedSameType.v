(** If the selected operand has the enclosing application's original
    classifier, both queries pass directly through its physical edge.
    This applies to arbitrary classifiers, including dependent products. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedRegisteredChildren
 ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedPhysicalSourceQueries ArithmeticDevelopedSelectedFiringRows ArithmeticDevelopedSelectedQueryReturn
 ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyHead ArithmeticUniformSweepBetaSource ArithmeticTypedSourceTransfer
 ArithmeticDevelopedDestinationQueries ArithmeticDevelopedPhysicalStructuralRules ArithmeticFusedSymbolicOffsetRoot ArithmeticOriginalApplicationOccurrences.
Module ArithmeticDevelopedSelectedSameType.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation result:=ArithmeticDevelopedPhysicalCopyRules.result.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Ltac field0 h := ea_project h.
Section Current.
Context {G X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (n:=s 1)(ev:event G X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_site x B l u m g h W (child:derives G(reg X Z P w(addr n a)x l u m B g h))(trail:track G p(a 4)u m n(s 3)(s 5))
 (same:derives G(Eq W B))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 destruct ev as [acct level money ih site es kids fr align cp post lhs rhs].
 pose(sel:=ArithmeticDevelopedSelectedFiringRows.selected G p s r d kind F0 Copy mark flag fr align cp post body fired).
 pose(hit:=and_left _ _ _ sel);pose(label:=and_left _ _ _ (and_right _ _ _ sel)).
 destruct trail as [[first last]path].
 pose(right:=ArithmeticDevelopedPhysicalSourceQueries.use _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rhs child first last path).
 pose(guard:=and_right _ _ _ (ArithmeticFusedOccurrenceCopySweep.inputs _ _ _ _ _ _ _ kids)).
 apply and_intro;[eapply ArithmeticDevelopedSelectedQueryReturn.on_sweep|eapply ArithmeticDevelopedSelectedQueryReturn.on_endpoint];
 first[exact same|exact hit|exact label|exact guard|exact(and_left _ _ _ right)|exact(and_right _ _ _ right)].
Qed.
End Current.
Section Requested.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(n:=s 1)(ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_destination fn x W o l u m g h Y (caller:derives G(orig X(Succ n)(a 1)fn x W o))
 (child:derives G(reg X Z P w(addr n a)x l u m(o 0)g h))(trail:track G p(a 4)u m n(s 3)(s 5))
 (same:derives G(Eq W(o 0)))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):derives G(result X K Y a D p w s r mark W).
Proof.
 pose(got:=at_site ev x(o 0)l u m g h W child trail same body fired).
 destruct ev as [[auth yes root decl res paid place my0]level money ih site es kids fr align cp post lhs rhs].
 apply and_intro;[exact(and_left _ _ _ got)|].
 eapply(ArithmeticDevelopedDestinationQueries.to_checker _ _ _ _ _ _ _ _ _ n(w 4)(a 1)D(w 5)(binary TApp fn x)W _ _ _ _ _ Y res paid
 (ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place));[field0(and_left _ _ _ caller)|exact my|exact(and_right _ _ _ got)].
Qed.
End Requested.
End ArithmeticDevelopedSelectedSameType.
Print Assumptions ArithmeticDevelopedSelectedSameType.at_site.
Print Assumptions ArithmeticDevelopedSelectedSameType.at_destination.
