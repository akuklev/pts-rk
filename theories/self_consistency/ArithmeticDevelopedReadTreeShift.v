(** Construct the actual shift of the current replacement in the compact
    checker using the uniform bound of the original typing clock. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticDevelopedCompactPackage ArithmeticDevelopedTypingClockOffset ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedOperandScene ArithmeticFusedSelectedResultInputs ArithmeticFusedPathDeclarationRawPrice ArithmeticPolynomialShiftSyntax
 ArithmeticProjectedRawInput ArithmeticProjectedNormalInputs ArithmeticFusedRetainedPaidReturn ArithmeticSourceModelWitnesses
 ArithmeticTypedEnvironmentSyntax ArithmeticParallelPassObservation.
Module ArithmeticDevelopedReadTreeShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation cash:=ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation raw K u ur:=(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]).
Local Opaque iterate.
Theorem observe G Q K F T R budget v r n k E D u X
 (res:sup G Q K(dst F T R)F T R budget v r)(paid:derives G(cash v K))(place:derives G(scene Q F v r n k E D u))
 (nn:derives G(Le n(normal_bound Q)))(uu:derives G(Le u(cap Q)))
 (go:forall J f ur,mv G J f->derives J(raw(rm f K)(rn f u)ur)->derives J(rename_formula f X)):derives G X.
Proof.
 pose(M:=dst F T R);pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(base:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(n0:=transitive _ _ _ _ nn base).
 pose(u0:=transitive _ _ _ _ uu(monotone 21 _ _ _ base)).
 assert(normal:derives G(nf M n u)).
 { eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ place)))|].
   intros J f V m pt;rewrite ArithmeticHereditaryNormalSyntax.normal_rename;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt))). }
 pose(scope:=ArithmeticFusedRetainedPaidReturn.scope G M v n u mm(and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.paid res))
   (transitive _ _ _ _ n0(increasing 652 G v))(transitive _ _ _ _ u0(height_monotone 21 652 ltac:(lia)G v))normal).
 pose(price:=ArithmeticFusedPathDeclarationRawPrice.shift_space G(iterate 21 v)n u(transitive _ _ _ _ n0(increasing 21 G v))u0).
 rewrite <-iterate_add in price.
 pose(room:=transitive _ _ _ _ price(transitive _ _ _ _ (height_monotone (256+21) 850 ltac:(lia)G v)(and_left _ _ _ paid))).
 eapply(ArithmeticFusedSelectedResultInputs.shifted G n u X scope).
 intros J f ur more sh after.
 pose(su:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more scope).
 pose proof(more _ room)as bound;cbn[rename_formula]in bound;rewrite ArithmeticPolynomialShiftSyntax.capacity_rename in bound.
 pose proof(more _ (original_model _ _ (ArithmeticFusedPathDeclarationProductRanks.compact res)))as mk;rewrite model_rename in mk.
 exact(go J f ur more(and_left _ _ _ (ArithmeticFusedPathDeclarationRawPrice.shift J _ _ _ _ ur mk su sh bound))).
Qed.
End ArithmeticDevelopedReadTreeShift.
Print Assumptions ArithmeticDevelopedReadTreeShift.observe.
