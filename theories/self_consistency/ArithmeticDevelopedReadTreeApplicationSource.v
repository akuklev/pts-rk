(** Invert an original typed application and spend its strict predecessor on the actual argument. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicVariableDepth ArithmeticDevelopedTypingReadClock ArithmeticFusedBinderClassifierRows ArithmeticBinderSkeletonCertified
 ArithmeticDevelopedCompactPackage ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticTypingRowDescent
 ArithmeticFusedOperandScene ArithmeticBinderSkeletonGrammar ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeFixed ArithmeticDevelopedNeutralRows ArithmeticDevelopedTypingClockOffset ArithmeticSourceModelWitnesses
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticDevelopedReadTreeNeutralApplication ArithmeticDevelopedReadTreeClock ArithmeticDevelopedReadTreeBudget ArithmeticTypedSourcePackets ArithmeticArgumentPruning ArithmeticCheckerFacts ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters.
Module ArithmeticDevelopedReadTreeApplicationSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation input:=ArithmeticDevelopedTypingReadClock.inputs.
Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result.
Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap. Local Abbreviation it:=iterate. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation leaf:=ArithmeticBinderSkeletonGrammar.leaf_tag. Local Opaque iterate.
Local Abbreviation vt:=(unary TVar). Local Abbreviation app:=(binary TApp).
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation tick:=ArithmeticDevelopedReadTreeClock.line.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation room:=ArithmeticDevelopedReadTreeNeutralApplication.room.
Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base.
Theorem at_rule G Q K F T R b v r j n k E D u fn a W goal (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(fund:derives G(paid v K))(previous:derives G(tick Q K M F v r(cap Q)j))
 (point:derives G(input Q M F v r(cap Q)(Succ j)n k E D u(app fn a)W))
 (go:forall J f U V ca i cb l raw script fee,ArithmeticSourceModelWitnesses.extends G J f->
   derives J(ArithmeticFusedPathDeclarationApplicationSource.mixture(rm f Q)(rm f M)(rn f j)(Succ(rn f n))(rn f E)
     (rn f fn)(rn f a)(rn f W)U V ca i cb l raw script fee)->
   room J(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f fn)(rn f a)->
   derives J(input(rm f Q)(rm f M)(rf f F)(rn f v)(rr f r)(cap(rm f Q))(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f fn)(binary TPi U V))->
   derives J(input(rm f Q)(rm f M)(rf f F)(rn f v)(rr f r)(cap(rm f Q))(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f a)U)->
   derives J(result true(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f a))->derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(site:=and_left _ _ _ point);pose(us:=and_left _ _ _ (and_right _ _ _ point)).
 pose(fit:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ point))).
 pose(old:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ point))).
 pose(typed:=and_left _ _ _ (and_left _ _ _ old));pose(norm:=and_right _ _ _ (and_left _ _ _ old)).
 pose(occ:=and_intro _ _ _ typed(and_right _ _ _ old)).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(nn:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed))qb).
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ site))).
 assert(space:room G K v n k u fn a).
 { constructor;[exact(ArithmeticFusedPathDeclarationProductRanks.compact res)|exact fund| | | |].
   - eapply transitive;[exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed)qb)|apply increasing].
   - eapply transitive;[exact nn|apply increasing].
   - eapply transitive;[exact(transitive _ _ _ _ cut nn)|apply increasing].
   - eapply transitive;[exact us|];eapply transitive;[apply monotone;exact qb|apply height_monotone;lia]. }
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 eapply(ArithmeticFusedPathDeclarationApplicationSource.descend_mixed G Q M j(Succ n)E(app fn a)W fn a _ mq fit
 (ArithmeticFusedPathDeclarationProductRanks.normal res)norm occ(eq_reflexivity G _)).
 intros J f U V ca i cb l raw script fee more data.
 pose proof(more _ site)as pos0;rewrite ArithmeticFusedOperandScene.scene_ren in pos0.
 pose proof(more _ us)as us0;cbn[rename_formula]in us0;rewrite ArithmeticDevelopedTypingClockOffset.cap_ren in us0.
 pose(jb:=more _ (ArithmeticCallBounds.forget_successor _ _ _ fit)).
 pose(oprow:=and_left _ _ _ data);pose(arg:=and_left _ _ _ (and_right _ _ _ data)).
 pose proof(more _ previous)as prev;rewrite ArithmeticDevelopedReadTreeClock.line_ren,ArithmeticDevelopedTypingClockOffset.cap_ren in prev.
 pose(left:=and_intro _ _ _ pos0(and_intro _ _ _ us0(and_intro _ _ _ jb oprow))).
 pose(right:=and_intro _ _ _ pos0(and_intro _ _ _ us0(and_intro _ _ _ jb arg))).
 exact(go J f U V ca i cb l raw script fee more data(ArithmeticDevelopedReadTreeNeutralApplication.later more space)left right
   (ArithmeticDevelopedReadTreeClock.use _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prev right)).
Qed.
Theorem children G Q K F T R b v r j n k E D u fn a W goal (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(fund:derives G(paid v K))(previous:derives G(tick Q K M F v r(cap Q)j))
 (point:derives G(input Q M F v r(cap Q)(Succ j)n k E D u(app fn a)W))
 (go:forall J f U V,ArithmeticSourceModelWitnesses.extends G J f->
   room J(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f fn)(rn f a)->
   derives J(input(rm f Q)(rm f M)(rf f F)(rn f v)(rr f r)(cap(rm f Q))(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f fn)(binary TPi U V))->
   derives J(input(rm f Q)(rm f M)(rf f F)(rn f v)(rr f r)(cap(rm f Q))(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f a)U)->
   derives J(result true(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f a))->derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply(at_rule G Q K F T R b v r j n k E D u fn a W goal res fund previous point).
 intros J f U V ca i cb l raw script fee more _;exact(go J f U V more).
Qed.
End ArithmeticDevelopedReadTreeApplicationSource.
Print Assumptions ArithmeticDevelopedReadTreeApplicationSource.children.
