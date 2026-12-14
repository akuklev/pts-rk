(** Type both components projected from the physical product return at
    the original operand grades. Use the retained domain row to reach
    the codomain occurrence under the next binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticFusedResidentFormation ArithmeticFusedResidentScene
 ArithmeticFusedOperandScene ArithmeticFusedOperandStamp ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticFusedPathDeclarationProductWindow ArithmeticCapturedBinderRows ArithmeticFusedSymbolicOffsetRoot ArithmeticTypingRowDescent ArithmeticTypedSourceTransfer
 ArithmeticTypedSourceProductTyping ArithmeticDevelopedClassifierNormal ArithmeticWorkerBodyLabelledLambda ArithmeticBinaryConstructors ArithmeticCallBounds
 ArithmeticHereditaryNormalSyntax ArithmeticFactTransport ArithmeticRankStampNodes ArithmeticFusedMarkedCountedProduct ArithmeticSourceStageSelection
 ArithmeticSelectedStampWitness ArithmeticSourceModelWitnesses ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedResidentProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation wide v:=(iterate 2471 v). Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend). Local Abbreviation srt:=(unary TSort). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation place:=ArithmeticFusedOperandScene.scene. Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation rn:=rename_term.
Local Opaque iterate.
Definition formation M n D a b ca i cb j:=And(sorted M n D a ca i)(sorted M(Succ n)(ext D a)b cb j).
Theorem both G Q K F T R v r j n k C D u f t X U V ca av cb bv tr hc ha l ra rb dh dk a b
 (M:=dst F T R)(res:sup G Q K M F T R(wide v)v r)(prev:derives G(stamp Q M M F v r j))
 (site:derives G(place Q F v r n k C D u))(fit:derives G(Le j(low Q)))(orig:derives G(mix Q M j(Succ n)C f t X U V ca av cb bv tr hc ha))
 (ub:derives G(Le u(iterate 1150 v)))(value:derives G(Le(pi a b)(iterate 652 v)))(normal:derives G(nf M n(pi a b)))
 (ha0:derives G(Le dh(iterate 2352 v)))(hb0:derives G(Le dk(iterate 2352 v)))
 (shifted:derives G(fact(syntax_table M)(Succ(syntax_bound M))Shift[Zero;u;l]))
 (left:derives G(row M n k u U ra dh a))(right:derives G(row M(Succ n)(Succ k)l V rb dk b)):
 derives G(formation M n D a b ca av cb bv).
Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res). pose(ready:=ArithmeticFusedPathDeclarationProductRanks.ready res).
 pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid res). pose(qsize:=ArithmeticFusedPathDeclarationProductRanks.qsize res).
 pose(au:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G TPi a b))value).
 pose(bu:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.second_bound G TPi a b))value).
 pose(oldU:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ orig))).
 pose(oldV:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ orig)))).
 pose(dom:=ArithmeticFusedResidentFormation.domain G Q K F T R(wide v)v r j n k C D u f t X U V ca av cb bv tr hc ha ra dh a res prev site fit orig left
 (transitive _ _ _ _ ha0(height_monotone 2352 3157 ltac:(lia)G v))(transitive _ _ _ _ au(height_monotone 652 1451 ltac:(lia)G v))).
 pose(children:=ArithmeticTypedSourceProductTyping.normal_children G M n a b mm normal).
 pose(oldty:=and_left _ _ _ oldV). pose(cb0:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 oldty).
 pose(ctx:=transitive _ _ _ _ cb0(transitive _ _ _ _ (and_right _ _ _ qsize)(increasing 1150 G v))).
 pose(next:=ArithmeticFusedResidentScene.extend G Q K M F T R v r n k C D u U a ra dh l (srt ca)ca av res site ctx
 (and_left _ _ _ oldU)left shifted ub(transitive _ _ _ _ au(height_monotone 652 1150 ltac:(lia)G v))ha0(and_left _ _ _ children)dom).
 pose(typing:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ orig))).
 pose(prod:=ArithmeticDevelopedClassifierNormal.fixed _ _ _ _ _ _ _ _ (and_left _ _ _ ready)mm qsize room typing).
 pose(cod_nf:=and_right _ _ _ (ArithmeticTypedSourceProductTyping.normal_children G M(Succ n)U V mm prod)).
 pose(observed:=ArithmeticFusedPathDeclarationApplicationSource.together _ _ _ _ _ _ _ _ oldV cod_nf).
 apply and_intro;[exact dom|apply and_intro].
 - eapply(ArithmeticFusedResidentFormation.sorted_at G Q K M F T R(wide v)v r j(Succ n)(Succ k)(ext C U)(ext D a)l V cb rb dk b res prev next fit observed right).
   + eapply transitive;[exact hb0|eapply transitive;[apply(height_monotone 2352 3413);lia|exact(and_left _ _ _ room)]].
   + eapply transitive;[exact bu|eapply transitive;[apply(height_monotone 652 3413);lia|exact(and_left _ _ _ room)]].
 - eapply ArithmeticTypedSourceTransfer.numeric;[exact(ArithmeticFusedPathDeclarationProductRanks.incl res)|field orig].
Qed.
End ArithmeticFusedResidentProduct.
Print Assumptions ArithmeticFusedResidentProduct.both.
