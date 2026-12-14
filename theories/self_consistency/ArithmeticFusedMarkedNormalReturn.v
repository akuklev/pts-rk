(** Construct a typed return product without supplying either callee output
    or a read at the later operand. The comparison starts with the caller's
    real input and works at any chosen digit of its recorded history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassBounds ArithmeticParallelPassObservation
 ArithmeticProjectedRawInput ArithmeticFusedHigherReturnCost ArithmeticFusedOuterSourceSelect ArithmeticSourceBinderOffsets ArithmeticFusedMarkedNormalCallee
 ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticFusedMarkedCalleeHistory ArithmeticFusedMarkedCallerReturn ArithmeticFusedMarkedCalleeGrades
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedProductFrame ArithmeticFusedCompactVariableOrigin ArithmeticRankedLookupInterfaces ArithmeticFusedMarkedOperandHistory
 ArithmeticTypedEnvironmentSyntax ArithmeticCapturedDependentApplication ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticTypedSourcePackets
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticDiscreteOrder ArithmeticGreedyBetaInterfaces ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticFusedSymbolicReadProduct ArithmeticFusedSymbolicClassifierHead ArithmeticFusedSymbolicFiringProduct ArithmeticFusedOccurrenceCopySpineNeutralSource
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedZeroHead ArithmeticOriginalApplicationOccurrences.
Module ArithmeticFusedMarkedNormalReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation pass:=ArithmeticParallelPassObservation.frame. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sc_up:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation one:=(Succ Zero). Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room. Local Abbreviation input:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work. Local Abbreviation val:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation slot:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation prod:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation caller:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation domcode c:=(ArithmeticGreedyBetaInterfaces.domain_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).
Local Abbreviation codcode c:=(ArithmeticGreedyBetaInterfaces.body_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).

Definition returned G n D A t C y ca i cb j a b sa av sb bv Z:=forall J f M u z br bd cr cd,mv G J f->
 derives J(conditions M)->
 derives J(row M (slot (rn f n)(rn f D)(rn f y)(rn f A)(rn f C)u z(rn f ca)(rn f i)(rn f cb)(rn f j))(rn f t)br bd cr cd)->
 derives J(Eq z (pi(rn f a)(rn f b)))->derives J(typed M (rn f n)(rn f D)u (pi(rn f a)(rn f b)))->
 derives J(grades M (rn f n)(rn f D)(rn f a)(rn f b)(rn f sa)(rn f av)(rn f sb)(rn f bv))->
 derives J(fact(syntax_table M)(Succ(syntax_bound M))Maximum [Succ(rn f av);rn f bv;rn f j])->derives J(rename_formula f Z).

Theorem at_position G P N v n D A t C y ca i cb j q x endpoint len L idx old new U body F H price terminal dom cod sh root a b count I av bv Z
 (mp:derives G(conditions P))(paid:derives G(room N v))(bs:derives G(Le(syntax_bound P)v))(bn:derives G(Le(normal_bound P)v))
 (arg:derives G(input P n D y A ca i))(low:derives G(Le i one))(src:derives G(work true P n D A t C cb))(num:derives G(val P cb j))
 (sy:sc G n y)(st:sc G(Succ n)t)(sc0:sc G(Succ n)C)(fq:derives G(pass q))(sx:sc G n x)
 (at0:derives G(pos q n x endpoint len L idx y))(ad:adv G n C x old new)(path:prod G n U body F H price old terminal dom cod sh)
 (ref0:caller G root n D dom cod(pi a b)count I a b av bv)
 (use:returned G n D A t C y ca i cb j a b (domcode ref0) av (codcode ref0) bv Z):derives G Z.
Proof.
 eapply (ArithmeticFusedMarkedNormalCallee.row G P N v n D A t C y ca i cb j Z mp paid bs bn arg low src num sy st sc0).
 intros J f u z m K g M br bd cr cd more mm original term0. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun l=>g(f l)). pose (both:=join _ _ _ _ _ m more).
 pose (s:=slot(rn fg n)(rn fg D)(rn fg y)(rn fg A)(rn fg C)(rn g u)(rn g z)(rn fg ca)(rn fg i)(rn fg cb)(rn fg j)).
 assert (call:derives K(row M s (rn fg t)br bd cr cd)).
 { unfold row,act,slot in original;cbn [nth] in original;repeat rewrite rename_term_comp in original;exact original. }
 change (derives K(ty M(rn g(rn f n))(rn g(rn f D))(rn g u)(rn g z))) in term0;rewrite !rename_term_comp in term0.
 pose (ref1:=ArithmeticFusedMarkedCallerReturn.interface_up _ _ _ _ _ _ _ _ _ _ _ _ ref0 K fg both).
 pose (ad1:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ both ad).
 pose (path1:=ArithmeticFusedSymbolicClassifierHead.product_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ both path).
 pose proof(both _ at0) as loc;rewrite ArithmeticFusedMarkedOperandHistory.position_ren in loc.
 pose (match0:=ArithmeticFusedMarkedCallerReturn.at_digit K M(ren fg q)s(rn fg t)br bd cr cd
   (rn fg x)(rn fg old)(rn fg new)(rn fg U)(rn fg body)(rn fg F)(rn fg H)(rn fg price)(rn fg terminal)(rn fg dom)(rn fg cod)
   (rn fg sh)(ren fg root)(rn fg a)(rn fg b)(rn fg count)(rn fg I)(rn fg av)(rn fg bv)(rn fg endpoint)(rn fg len)(rn fg L)(rn fg idx)
   mm ltac:(lift both fq ArithmeticParallelPassObservation.frame_rename)(sc_up _ _ _ _ _ both sx)(sc_up _ _ _ _ _ both sc0)
   ad1 path1 ref1 (and_left _ _ _ loc)(and_left _ _ _ (and_right _ _ _ loc))(and_right _ _ _ (and_right _ _ _ loc)) call).
 pose (eq0:=and_left _ _ _ match0). pose (ranks:=and_left _ _ _ (and_right _ _ _ match0)).
 eapply (use K fg M(rn g u)(rn g z)br bd cr cd both mm call eq0);[| |exact (and_right _ _ _ (and_right _ _ _ match0))].
 - apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact term0];repeat first[split|apply eq_reflexivity|exact eq0|exact tt]|field call].
 - destruct ref0;exact ranks.
Qed.
End ArithmeticFusedMarkedNormalReturn.
Print Assumptions ArithmeticFusedMarkedNormalReturn.at_position.
