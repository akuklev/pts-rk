(** Fund the whole restored classifier in the same compact checker that
    will project the two dependent child rows. Both scopes and the size
    bound come from the original operand and operator typings. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticProjectedRawInput ArithmeticDevelopedRestoredClassifier ArithmeticDevelopedCertifiedShift ArithmeticRankStampNodes ArithmeticDevelopedGapPrice ArithmeticDevelopedCompactPackage
 ArithmeticFusedMarkedCallerReturn ArithmeticFusedMarkedCalleeHistory ArithmeticTermTowerBounds ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticDomainSyntax
 ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticCapturedBinderRows.
Module ArithmeticDevelopedRestoredClassifierClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers. Local Abbreviation value:=ArithmeticProjectedRawInput.value.
Local Opaque ArithmeticTermTowerBounds.iterate.
Theorem at_classifier G Q M K v n k D E arg V fn T target
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(mk:derives G(conditions K))(wide:derives G(covers M Q))
 (space:derives G(Le(normal_bound Q)v))(pay:derives G(funded v K))(cut:derives G(Le k n))
 (replacement:derives G(ty Q n D arg V))(operator:derives G(ty Q(Succ n)E fn T))(weak:derives G(link k V T))
 (go:ArithmeticDevelopedGapPrice.output G K n k arg T V target):derives G target.
Proof.
 pose(nn:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible G Q n D arg V 0 replacement)space).
 pose(sc:=ArithmeticDevelopedRestoredClassifier.term_scopes G Q M).
 pose(norm:=ArithmeticFusedMarkedCalleeHistory.classifier_normal G Q M n D arg V mq mm(and_left _ _ _ wide)(and_right _ _ _ wide)replacement).
 eapply(ArithmeticProjectedRawInput.observe G v n k arg T target).
 - exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|exact(and_left _ _ _ (sc n D arg V mq mm wide replacement))].
 - exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|exact(and_right _ _ _ (sc(Succ n)E fn T mq mm wide operator))].
 - exact cut.
 - exact nn.
 - exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible G Q n D arg V 2 replacement)space).
 - exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible G Q(Succ n)E fn T 3 operator)space).
 - intros J f y more [R raw sub sy bound].
   pose(same:=ArithmeticDevelopedCertifiedShift.cancel J(rn f k)(rn f V)(rn f T)_ R(rn f arg)y
    ltac:(lift more weak ArithmeticDevelopedCertifiedShift.witness_ren)raw sub).
   assert(saved:value J(rn f v)(rn f n)(rn f k)(rn f arg)(rn f T)(rn f V)).
   { refine(ArithmeticProjectedRawInput.Value _ _ _ _ _ _ _ R raw _ _ _).
     - eapply ArithmeticFactTransport.transport;[|exact sub];repeat first[split|apply eq_reflexivity|exact same|exact tt].
     - destruct sy as [W [S0 [ms rs]]];exists W,S0;split;[exact ms|eapply ArithmeticFactTransport.transport;[|exact rs];repeat first[split|apply eq_reflexivity|exact same|exact tt]].
     - eapply left_equality;[exact same|exact bound]. }
   pose proof(more _ pay)as funds;rewrite ArithmeticDevelopedCompactPackage.funded_ren in funds.
   eapply(ArithmeticDevelopedGapPrice.fixed J(rm f K)(rm f M)(rn f v)(rn f n)(rn f k)(rn f arg)(rn f T)(rn f V)_
    ltac:(lift more mk conditions_rename)ltac:(lift more mm conditions_rename)ltac:(lift more norm ArithmeticHereditaryNormalSyntax.normal_rename)).
   + eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 306 850);lia|exact(and_left _ _ _ funds)].
   + eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 306 850);lia|exact(and_right _ _ _ funds)].
   + exact(more _ nn).
   + exact saved.
   + intros I g d next result;rewrite ArithmeticDomainSyntax.rename_formula_comp.
     rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in result.
     exact(go I(fun i=>g(f i))d(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)result).
Qed.
End ArithmeticDevelopedRestoredClassifierClock.
Print Assumptions ArithmeticDevelopedRestoredClassifierClock.at_classifier.
