(** Price a copied function before its first sweep. If its grade cannot
    pay the call then its exact copied head is a registered variable spine. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFusedBinderInertClock ArithmeticFusedBinderInertOperators
 ArithmeticFusedBinderSpinePrice ArithmeticFusedStampedSpinePrice ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandScene ArithmeticTypingRowDescent ArithmeticNeutralSpineGrade ArithmeticTypedProductGrades
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticTypedSourceTransfer ArithmeticJointBetaInputs ArithmeticTermTowerBounds ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedOccurrenceCopySpineSweep ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticFusedOccurrenceCopyHead.
Module ArithmeticFusedBinderOperatorOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation place:=ArithmeticFusedOperandScene.scene. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation app:=(binary TApp).
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation raw K k u t x:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;x]).
Definition paid M n C X av bv rank:=And(ArithmeticTypedProductGrades.bounds av bv rank)(ArithmeticNeutralSpineGrade.priced M rank(Succ n)C X).
Theorem at_copy G Q K N F T R budget v r n k C D u j f a X U V c av d bv tr hc ha fr B (M:=dst F T R)
 (rs:res G Q K N F T R budget v r)(scene:derives G(place Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (normal:derives G(nf N(Succ n)(app f a)))(source:derives G(mix Q N j(Succ n)C f a X U V c av d bv tr hc ha))
 (sub:derives G(raw M k u f fr))(cost:derives G(Le fr B)):derives G(Or(paid M n C X av bv(r 8))(inert B fr)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mq:=and_left _ _ _ cfg). pose(mm:=and_left _ _ _(and_right _ _ _ cfg)).
 pose(mn:=ArithmeticFusedPathDeclarationProductRanks.normal rs). pose(iq:=ArithmeticFusedPathDeclarationProductRanks.incl rs).
 pose(all:=ArithmeticFusedBinderInertOperators.all_rows G Q M N M n C k u(r 8)B mq mm mn mm iq(ArithmeticFusedBinderSpinePrice.source_basis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs scene)).
 pose proof(all_elim G _ j all)as prev;rewrite ArithmeticFusedBinderInertClock.inst_row in prev.
 pose(neg:=ArithmeticJointBetaInputs.source_not_lambda _ _ _ _ _ mn normal).
 pose(result:=ArithmeticFusedBinderInertClock.use G Q M N M n C k u(r 8)B j f U V fr prev
 (and_intro _ _ _ fit(and_intro _ _ _ (and_left _ _ _ source)(and_intro _ _ _ neg sub)))cost).
 eapply or_elim;[exact result|apply or_left|apply or_right,here].
 eapply ArithmeticNeutralSpineGrade.application;[apply under;exact mm|apply under;exact iq|apply under;exact(ArithmeticFusedStampedSpinePrice.original_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ source)|apply here].
Qed.
Theorem at_lifted_firing G M n C X av bv rank B fr P depth mark output label
 (choice:derives G(Or(paid M n C X av bv rank)(inert B fr)))(table:derives G(ArithmeticLiftedPassConstructors.tables P))
 (room:derives G(Le(P 0)B))(pass:derives G(ArithmeticLiftedPassConstructors.seen P depth fr mark output label))
 (fires:derives G(ArithmeticFusedOccurrenceCopyHead.shape true output)):derives G(paid M n C X av bv rank).
Proof.
 eapply or_elim;[exact choice|apply here|apply false_elim].
 eapply imp_elim;[eapply ArithmeticFusedOccurrenceCopySpineClosed.no_lambda;eapply ArithmeticFusedOccurrenceCopySpineSweep.move;
   [apply under;exact table|apply under;exact room|apply under;exact pass|apply here]|apply under;exact fires].
Qed.
End ArithmeticFusedBinderOperatorOrigin.
Print Assumptions ArithmeticFusedBinderOperatorOrigin.at_copy.
Print Assumptions ArithmeticFusedBinderOperatorOrigin.at_lifted_firing.
