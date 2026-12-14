(** Compare the returned classifier with its caller's two graded product
    components at the lower row constructed from the stamped beta firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticFusedMarkedCalleeGrades ArithmeticFusedHigherFiringInterface
 ArithmeticFusedSymbolicFiringProduct ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicClassifierAdvance ArithmeticCapturedLowerEntry
 ArithmeticCapturedDependentApplication ArithmeticCapturedLiteralEntry ArithmeticFusedCopiedBetaFactors ArithmeticFusedStampedBetaEntry
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandStamp ArithmeticFusedOperandScene
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypingRowDescent ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders
 ArithmeticCapturedInnerReadCases ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassBounds ArithmeticDomainSyntax.
Module ArithmeticFusedStampedBetaGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation site:=ArithmeticFusedSymbolicResidualProduct.exposed. Local Abbreviation left:=ArithmeticFusedSymbolicResidualProduct.left. Local Abbreviation right:=ArithmeticFusedSymbolicResidualProduct.right.
Local Abbreviation ref:=ArithmeticFusedMarkedCalleeGrades.reference. Local Abbreviation ret:=ArithmeticFusedMarkedCalleeGrades.return_to.
Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation ans:=ArithmeticFusedCopiedBetaFactors.answer.
Lemma later G s ca i cb k Z J f (m:mv G J f)(go:ret G s ca i cb k Z):ret J(act f s)(rn f ca)(rn f i)(rn f cb)(rn f k)(rename_formula f Z).
Proof.
 intros K g M a b next mm shape grades maximum;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 unfold act in shape,grades,maximum;repeat rewrite rename_term_comp in shape;repeat rewrite rename_term_comp in grades;repeat rewrite rename_term_comp in maximum.
 exact(go K _ M a b(join _ _ _ _ _ m next)mm shape grades maximum).
Qed.
Theorem bounded G P M v s t old new U V depth dl dr a b ca i cb k Z
 (mp:derives G(conditions P))(mm:derives G(conditions M))(call:derives G(rows M v s t))(ad:adv G(s 0)(s 4)(s 2)old new)
 (at0:site G(s 0)old new U V depth)(src:derives G(ref P(s 0)(s 1)(left _ _ _ _ _ _ _ at0)(right _ _ _ _ _ _ _ at0)dl dr a b ca i cb k))
 (go:ret G s ca i cb k Z):derives G Z.
Proof.
 eapply(ArithmeticCapturedDependentApplication.open_rows G M v s t Z call);intros J f x h y j m row.
 pose(step:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m ad).
 pose(seen:=ArithmeticFusedHigherFiringInterface.exposed_up _ _ _ _ _ _ _ _ _ m at0).
 eapply(ArithmeticFusedMarkedCalleeGrades.formation J(rename_parameters f P)(rename_parameters f M)(act f s)(rn f t)x h y j(rn f old)(rn f new)(rn f U)(rn f V)(rn f depth)(rn f dl)(rn f dr)(rn f a)(rn f b)(rn f ca)(rn f i)(rn f cb)(rn f k)_
 ltac:(lift m mp conditions_rename)ltac:(lift m mm conditions_rename)row step seen).
 - exact(ArithmeticFusedMarkedCalleeGrades.reference_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at0 _ _ m src).
 - exact(later _ _ _ _ _ _ _ _ _ m go).
Qed.
Lemma consume G P M v n D an A C F z ca av cb bv fn old new U V dep dl dr a b ca0 i cb0 k Z
 (s:=slots n D an A C F z ca av cb bv)(mp:derives G(conditions P))(mm:derives G(conditions M))(ad:adv G n C an old new)
 (at0:site G n old new U V dep)(src:derives G(ref P n D(left _ _ _ _ _ _ _ at0)(right _ _ _ _ _ _ _ at0)dl dr a b ca0 i cb0 k))
 (go:ret G s ca0 i cb0 k Z):ans G M v n D an A C F z ca av cb bv fn Z.
Proof.
 intros J f ann t m shape call.
 pose(step:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m ad).
 pose(seen:=ArithmeticFusedHigherFiringInterface.exposed_up _ _ _ _ _ _ _ _ _ m at0).
 pose(s1:=slots(rn f n)(rn f D)(rn f an)(rn f A)(rn f C)(rn f F)(rn f z)(rn f ca)(rn f av)(rn f cb)(rn f bv)).
 eapply(bounded J(rename_parameters f P)(rename_parameters f M)(rn f v)s1 t(rn f old)(rn f new)(rn f U)(rn f V)(rn f dep)(rn f dl)(rn f dr)(rn f a)(rn f b)(rn f ca0)(rn f i)(rn f cb0)(rn f k)_
 ltac:(lift m mp conditions_rename)ltac:(lift m mm conditions_rename)call step seen).
 - exact(ArithmeticFusedMarkedCalleeGrades.reference_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at0 _ _ m src).
 - intros K g Y c e more my eq0 grades maximum.
   eapply(later G s ca0 i cb0 k Z _ _ m go K g Y c e more my);[exact eq0|exact grades|exact maximum].
Qed.

Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields.
Local Abbreviation pi:=(binary TPi).  
 Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).

Theorem at_firing G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A script end0 w P0 old new U0 V0 dep dl dr a0 b0 ca0 i cb0 j0 Z
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (original:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))(product:derives G(row K n k u(pi U V)xp dp P))
 (kids:derives G(fields K false n k u U V xp dp P l))(cls:derives G(row K n k u X z d A))(edge:derives G(beta K n fr ar script end0 w))
 (mp:derives G(conditions P0))(ad:adv G n(l 6)an old new)(at0:site G n old new U0 V0 dep)
 (src:derives G(ref P0 n D(left _ _ _ _ _ _ _ at0)(right _ _ _ _ _ _ _ at0)dl dr a0 b0 ca0 i cb0 j0))
 (go:ret G(slots n D an(l 5)(l 6)end0 A ca av cb bv)ca0 i cb0 j0 Z):derives G Z.
Proof.
 eapply(ArithmeticFusedStampedBetaEntry.at_firing G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A script end0 w Z res prev geo fit original rf ra product kids cls edge).
 exact(consume G P0 M v n D an(l 5)(l 6)end0 A ca av cb bv fn old new U0 V0 dep dl dr a0 b0 ca0 i cb0 j0 Z mp
 (ArithmeticFusedPathDeclarationProductRanks.normal res)ad at0 src go).
Qed.
End ArithmeticFusedStampedBetaGrades.
Print Assumptions ArithmeticFusedStampedBetaGrades.at_firing.
