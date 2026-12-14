(** Type both endpoints of an application in its destination checker.
    The operator's sort is computed from the two recovered component grades. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTypedSourceTransfer
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticFusedOperandScene ArithmeticFusedOperandStamp ArithmeticTypingRowDescent ArithmeticDevelopedSelectedParentRows
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedExposedCalleeRow
 ArithmeticFusedCalleeProductRead ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticRankedLookupInterfaces
 ArithmeticWorkerBodyLabelledLambda ArithmeticFusedCompactVariableOrigin ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation.
Module ArithmeticDevelopedReadTreeOperatorTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation ob:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation pi:=(binary TPi).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation sorts:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Opaque iterate.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

Section Inputs.
Context {G Q K F T R budget v r} {j : term} {n k E D u} (M:=dst F T R)
 (res:sup G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r(low Q)))
 (site:derives G(scene Q F v r n k E D u)).
Lemma at_sort t W raw h y pr d C ca i
 (source:derives G(ob Q M j(Succ n)E t W))(subject:derives G(row K n k u t raw h y))
 (classifier:derives G(row K n k u W pr d C))(formed:derives G(sorts M n D C ca i)):
 derives G(typed M n D y C).
Proof.
 pose(fn:=and_left _ _ _ source).
 apply and_intro.
 - exact(ArithmeticDevelopedSelectedParentRows.typed_at_sort res paid n k E D u t W ca i raw h y pr d C site
    (and_right _ _ _ fn)(and_left _ _ _ fn)subject classifier formed).
 - exact(ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k u t raw h y(ArithmeticFusedPathDeclarationProductRanks.compact res)
    (ArithmeticFusedPathDeclarationProductRanks.normal res)(ArithmeticFusedPathDeclarationProductRanks.ksize res)
    (ArithmeticFusedPathDeclarationProductRanks.paid res)subject).
Qed.

End Inputs.
Section Application.
Context {G Q K F T R budget v r} {j : term} {n k E D u} (M:=dst F T R)
 (res:sup G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r(low Q)))
 (site:derives G(scene Q F v r n k E D u)).
Theorem operator fn U V raw script y pr d L B ca i cb l
 (source:derives G(ob Q M j(Succ n)E fn(pi U V)))(subject:derives G(row K n k u fn raw script y))
 (classifier:derives G(row K n k u(pi U V)pr d(pi L B)))(seen:derives G(grades M n D L B ca i cb l))
 (na:derives G(num Q ca i))(nb:derives G(num Q cb l)):derives G(typed M n D y(pi L B)).
Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res);pose(cash:=ArithmeticFusedPathDeclarationProductRanks.paid res).
 pose(size:=ArithmeticFusedPathDeclarationProductRanks.ksize res);pose(qb:=ArithmeticFusedPathDeclarationProductRanks.qsize res).
 pose(kt:=and_left _ _ _ (and_left _ _ _ source));pose(top:=height_monotone 1150 1200 ltac:(lia)G v).
 pose(N:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k u(pi U V)pr d(pi L B)(ArithmeticFusedPathDeclarationProductRanks.compact res)mm size cash classifier).
 pose(read0:=and_right _ _ _ classifier).
 pose(bnd:=transitive _ _ _ _ (and_right _ _ _ size)top).
 pose(eb:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 kt)(and_right _ _ _ qb)).
 pose(db:=ArithmeticFusedPathDeclarationProductWindow.tight G v E D(and_left _ _ _ site)(transitive _ _ _ _ eb(increasing 1150 G v))).
 assert(numbers:forall c z,derives G(num Q c z)->derives G(Le z(iterate 1200 v))).
 { intros c z nz;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound G _ _ Natural[c;z]1 nz)|].
   exact(transitive _ _ _ _ (and_left _ _ _ qb)(increasing 1200 G v)). }
 assert(small:ArithmeticFusedCalleeProductRead.bounds G(iterate 1200 v)[n;D;pi L B;i;l]).
 { intros [|[|[|[|[|p]]]]];cbn[nth];[|exact db| |exact(numbers ca i na)|exact(numbers cb l nb)|destruct p;apply zero].
   - exact(transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0 read0)bnd).
   - exact(transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 read0)bnd). }
 eapply(ArithmeticFusedExposedCalleeRow.product_sort G M(iterate 1200 v)n D L B ca i cb l _ mm
   (ArithmeticFusedExposedCalleeRow.at_window _ _ _ cash)small seen N).
 intros J f c z more formed;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply(@at_sort J(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)
  (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res)
  ltac:(lift more paid ArithmeticFusedOperandStamp.row_ren)ltac:(lift more site ArithmeticFusedOperandScene.scene_ren)
  (rn f fn)(pi(rn f U)(rn f V))(rn f raw)(rn f script)(rn f y)(rn f pr)(rn f d)(pi(rn f L)(rn f B))c z).
 - pose proof(more _ source)as h0;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticBinaryConstructors.binary_rename in h0;exact h0.
 - lift more subject ArithmeticCapturedBinderRows.row_ren.
 - pose proof(more _ classifier)as h0;rewrite ArithmeticCapturedBinderRows.row_ren,!ArithmeticBinaryConstructors.binary_rename in h0;exact h0.
 - exact formed.
Qed.

Theorem operand a U V raw script y pr d L B ca i cb l
 (source:derives G(ob Q M j(Succ n)E a U))(subject:derives G(row K n k u a raw script y))
 (classifier:derives G(row K n k u(pi U V)pr d(pi L B)))(seen:derives G(grades M n D L B ca i cb l)):
 derives G(typed M n D y L).
Proof.
 eapply(ArithmeticCapturedPairedBinders.one G K false n k u(pi U V)U V pr d(pi L B)_
   (ArithmeticFusedPathDeclarationProductRanks.compact res)(eq_reflexivity _ _)classifier).
 intros J f s more children;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 pose(eq0:=and_left _ _ _ (and_right _ _ _ children));rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 pose(dom:=ArithmeticBinaryConstructors.binary_first J TPi _ _ _ _ eq0).
 pose(rd:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ children))))).
 assert(lr:derives J(row(rm f K)(rn f n)(rn f k)(rn f u)(rn f U)(s 1)(s 3)(rn f L))).
 { apply and_intro;[exact(and_left _ _ _ rd)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ rd)];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact dom]]. }
 pose proof(more _ seen)as gr;rewrite ArithmeticRankedLookupInterfaces.grades_ren in gr.
 exact(@at_sort J(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)
   (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res)
   ltac:(lift more paid ArithmeticFusedOperandStamp.row_ren)ltac:(lift more site ArithmeticFusedOperandScene.scene_ren)
   (rn f a)(rn f U)(rn f raw)(rn f script)(rn f y)(s 1)(s 3)(rn f L)(rn f ca)(rn f i)
   ltac:(lift more source ArithmeticFusedPathDeclarationApplicationSource.observed_ren)ltac:(lift more subject ArithmeticCapturedBinderRows.row_ren)
   lr(and_left _ _ _ gr)).
Qed.
End Application.
End ArithmeticDevelopedReadTreeOperatorTyping.
Print Assumptions ArithmeticDevelopedReadTreeOperatorTyping.operator.
Print Assumptions ArithmeticDevelopedReadTreeOperatorTyping.operand.
