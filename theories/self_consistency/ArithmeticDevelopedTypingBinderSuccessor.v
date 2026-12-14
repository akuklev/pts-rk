(** The product and lambda cases of the original typing induction. The
    exact typing clause provides both child judgments at the predecessor,
    including the literal annotation when the lambda rule names its read. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeClock
 ArithmeticDevelopedTypingClockOffset ArithmeticDevelopedTypingReadClock ArithmeticDevelopedCompactPackage ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticWorkerBodyLabelledLambda
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticTypingRowDescent
 ArithmeticDevelopedReadTreeBinder ArithmeticDevelopedReadTreeShift ArithmeticDevelopedBinderDomainNumber ArithmeticReadbackSortGrade ArithmeticDomainSyntax ArithmeticDevelopedBinderPredecessor ArithmeticHereditaryNormalSyntax ArithmeticGuardedPlateauSource ArithmeticFusedOperandClock ArithmeticFusedZeroHead
 ArithmeticFusedPathDeclarationProductSource ArithmeticDevelopedDeclaredComponentGrades ArithmeticFactTransport
 ArithmeticRankStampNodes ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetRoot ArithmeticSourceModelWitnesses
 ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticCallBounds ArithmeticArgumentPruning.
Module ArithmeticDevelopedTypingBinderSuccessor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rec:=ArithmeticDevelopedReadTreeNodes.record. Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result.
Local Abbreviation cash:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base.
Local Abbreviation raw K u ur:=(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]).
Local Abbreviation opn:=ArithmeticCapturedBinderRead.node. Local Abbreviation binder:=ArithmeticCapturedBinderRead.binder.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap. Local Abbreviation tick:=ArithmeticDevelopedReadTreeClock.line.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation sort:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Opaque iterate.
Local Abbreviation input:=ArithmeticDevelopedTypingReadClock.inputs.
Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Theorem at_binder G lam Q K F T R budget v r j n k E D u a b W (M:=dst F T R)
 (res:sup G Q K M F T R budget v r)(paid:derives G(cash v K))(clock:derives G(stamp Q K M F v r(low Q)))
 (previous:derives G(tick Q K M F v r(cap Q)j))(root:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))
 (point:derives G(input Q M F v r(cap Q)(Succ j)n k E D u(binder lam a b)W)):
 derives G(result true K v n k u(binder lam a b)).
Proof.
 pose(site:=and_left _ _ _ point).
 pose(fit:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ point))).
 pose(old:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ point))).
 pose(typed:=and_left _ _ _ (and_left _ _ _ old)).
 pose(normal:=and_right _ _ _ (and_left _ _ _ old)).
 pose(inc:=and_intro _ _ _ typed(and_right _ _ _ old)).
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res));pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 assert(children:forall J f ca B,mv G J f->
    derives J(obs(rm f Q)(rm f M)(rn f j)(Succ(rn f n))(rn f E)(rn f a)(sort ca))->
    derives J(obs(rm f Q)(rm f M)(rn f j)(Succ(Succ(rn f n)))(xt(rn f E)(rn f a))(rn f b)B)->
    derives J(rename_formula f(result true K v n k u(binder lam a b)))).
 { intros J f ca B more dom bod.
   unfold binder;rewrite ArithmeticDevelopedReadTreeWitness.result_ren,ArithmeticBinaryConstructors.binary_rename.
   eapply(ArithmeticDevelopedBinderPredecessor.children (lam:=lam)(Q:=rm f Q)(F:=rf f F)(T:=rn f T)(R:=rn f R)(budget:=rn f budget)(r:=rr f r)(j:=rn f j)(E:=rn f E)(D:=rn f D)(ca:=ca)(B:=B)).
   constructor.
   - exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
   - lift more paid ArithmeticDevelopedCompactPackage.funded_ren.
   - lift more clock ArithmeticFusedOperandStamp.row_ren.
   - pose proof(more _ previous)as h;rewrite ArithmeticDevelopedReadTreeClock.line_ren,ArithmeticDevelopedTypingClockOffset.cap_ren in h;exact h.
   - lift more site ArithmeticFusedOperandScene.scene_ren.
   - exact(more _ (ArithmeticCallBounds.forget_successor _ _ _ fit)).
   - lift more root ArithmeticTypedEnvironmentSyntax.typing_rename.
   - pose proof(more _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed))as h;change(derives J(Le(rn f(binder lam a b))(rn f(normal_bound Q))))in h;unfold binder in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h.
   - exact dom.
   - exact bod. }
 destruct lam.
 - pose(subterms:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.LamNode (Succ n)a b mm normal).
   pose(chosen:=ArithmeticGuardedPlateauSource.descend G Q j(Succ n)E a b W fit(and_left _ _ _ typed)(and_right _ _ _ old)).
   eapply(ArithmeticFusedOperandClock.at_rule G Q M j(Succ n)E a b W _ mq mm normal chosen).
   intros J f A B c h more eq0 type0 dom cod bod.
   eapply(children J f c B more).
   + apply ArithmeticFusedPathDeclarationApplicationSource.together.
     * eapply ArithmeticDevelopedDeclaredComponentGrades.occurrence_equal;[apply eq_reflexivity|apply symmetry;exact eq0|exact dom].
     * assert(nr:derives G(ArithmeticHereditaryNormalSyntax.normal M(Succ n)a))by exact(and_left _ _ _ subterms).
       lift more nr ArithmeticHereditaryNormalSyntax.normal_rename.
   + apply ArithmeticFusedPathDeclarationApplicationSource.together;[|exact(and_right _ _ _ (and_left _ _ _ bod))].
     eapply ArithmeticDevelopedDeclaredComponentGrades.occurrence_equal;[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|apply symmetry;exact eq0]|apply eq_reflexivity|].
     apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ bod))|exact(and_right _ _ _ bod)].
 - eapply(ArithmeticFusedPathDeclarationProductSource.descend G Q M j(Succ n)E(binder false a b)W a b _ mq fit mm normal inc(eq_reflexivity _ _)).
   intros J f ca av cb bv c cv more items;eapply(children J f ca(sort cb)more);apply ArithmeticFusedPathDeclarationApplicationSource.together;field items.
Qed.
End ArithmeticDevelopedTypingBinderSuccessor.
Print Assumptions ArithmeticDevelopedTypingBinderSuccessor.at_binder.
