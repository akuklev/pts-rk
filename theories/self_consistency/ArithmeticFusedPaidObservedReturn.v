(** Spend the original intermediate room on both observed returns. The
    physical histories themselves bound the earlier operand, the named
    digit, the returned operator, its product, and the remaining clock. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticCapturedIntermediate ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticFusedPaidCopyBounds ArithmeticFusedPaidCopiedReturn ArithmeticFusedPaidLowerRow
 ArithmeticFusedMarkedCalleeHistory ArithmeticFusedCompactVariableOrigin ArithmeticProjectedRawInput ArithmeticFusedMarkedOperandHistory ArithmeticParallelPassObservation
 ArithmeticNeutralTraceReadback ArithmeticNormalHistorySyntax ArithmeticTypedSourceParallelContractum ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicReadProduct
 ArithmeticGreedyBetaInterfaces ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticSourceTypedEndpoint ArithmeticBinaryConstructors ArithmeticRankedLookupInterfaces.
Module ArithmeticFusedPaidObservedReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation path:=ArithmeticFusedSymbolicReadProduct.product. Local Abbreviation caller:=ArithmeticGreedyBetaInterfaces.interface.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows.
Local Abbreviation form:=ArithmeticFusedPaidLowerRow.formation. Local Abbreviation decl:=ArithmeticFusedMarkedCalleeHistory.declaration.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation target:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Opaque iterate.

Theorem at_histories G O P M Z q r root v n D y A t B F a b ca i cb j x endpoint len H idx word steps source cod_term U V
 cost old new terminal dom cod sh rounds L caller_a av caller_b bv whole
 (s:=slots n D y A B F(pi a b)ca i cb j)
 (mo:derives G(conditions O))(space:ArithmeticCapturedIntermediate.room G P M Z v)
 (fq:derives G(fr q))(fr0:derives G(fr r))(cs:derives G(Le(syntax_bound O)v))(cn:derives G(Le(normal_bound O)v))
 (sx:sc G n x)(sy:sc G n y)(st:sc G(Succ n)t)(sB:sc G(Succ n)B)(so:sc G n source)
 (budget:derives G(fee q whole v))(operand_graph:derives G(Le(r 0)(iterate 650 v)))(caller_budget:derives G(fee root rounds v))
 (callee:derives G(ty O n D source(pi A B)))(src:derives G(decl O s t))(operand:derives G(typed M n D y A))
 (out:derives G(target M n D F(pi a b)cb))(rk:derives G(grades M n D a b caller_a av caller_b bv))
 (run:derives G(next q n t x word steps F))(loc:derives G(pos r n x endpoint len H idx y))
 (head:derives G(read O(Succ n)cod_term cost(pi U V)))(ad:adv G n B x old new)
 (route:path G n source cod_term U V cost old terminal dom cod sh)(ref0:caller G root n D dom cod(pi a b)rounds L a b av bv):
 derives G(And(rows M v s t)(form M n D F a b cb j caller_a av caller_b bv)).
Proof.
 destruct space as [mm ip iz bs bn _ _ size _].
 pose(xy:=ArithmeticFusedPaidCopyBounds.position G r n x endpoint len H idx y v operand_graph loc).
 pose(finish:=ArithmeticFusedPaidCopyBounds.firing G q n t x word steps F v (and_left _ _ _ budget)run).
 pose(walk:=ArithmeticGreedyBetaInterfaces.product_path _ _ _ _ _ _ _ _ _ _ _ _ _ ref0).
 pose(tp:=ArithmeticFusedPaidCopyBounds.digit G(root 0)L Zero(pi a b)v (and_left _ _ _ caller_budget)
   (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ walk)).
 pose(pay:=height_monotone (1264+652) 3413 ltac:(lia) G v).
 eapply (ArithmeticFusedPaidCopiedReturn.at_histories G O M q r root (iterate 652 v)v n D y A t B F a b ca i cb j x endpoint len H idx word steps source cod_term U V
   cost old new terminal dom cod sh rounds L caller_a av caller_b bv mo mm fq fr0).
 - eapply transitive;[exact cs|apply increasing].
 - eapply transitive;[exact cn|apply increasing].
 - rewrite <-iterate_add;eapply transitive;[exact pay|exact bs].
 - rewrite <-iterate_add;eapply transitive;[exact pay|exact bn].
 - exact size.
 - exact sx.
 - exact sy.
 - exact st.
 - exact sB.
 - exact so.
 - exact(and_left _ _ _ xy).
 - eapply transitive;[exact(and_right _ _ _ xy)|apply increasing].
 - eapply transitive;[exact(and_right _ _ _ finish)|apply increasing].
 - eapply transitive;[exact tp|apply increasing].
 - exact(ArithmeticFusedPaidCopyBounds.cost G q whole steps v budget(and_left _ _ _ finish)).
 - exact(ArithmeticFusedPaidCopyBounds.cost G root rounds rounds v caller_budget(ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ walk)).
 - exact callee.
 - exact src.
 - exact operand.
 - exact out.
 - exact rk.
 - exact run.
 - exact loc.
 - exact head.
 - exact ad.
 - exact route.
 - exact ref0.
Qed.
End ArithmeticFusedPaidObservedReturn.
Print Assumptions ArithmeticFusedPaidObservedReturn.at_histories.
