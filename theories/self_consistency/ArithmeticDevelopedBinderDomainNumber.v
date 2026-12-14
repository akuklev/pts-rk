(** The original domain typing determines a numeral for its sort in the
    destination observer, even when the typing inversion retains only
    the sort term. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticTypedEnvironmentSyntax ArithmeticRankStampNodes
 ArithmeticDevelopedDeclaredComponentGrades ArithmeticAuxiliaryScope ArithmeticReadbackSortGrade ArithmeticScopeCarrier ArithmeticSuperdevelopmentSubstitutionHeight.
Module ArithmeticDevelopedBinderDomainNumber.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation sort:=(unary TSort).
Local Opaque iterate.
Theorem at_domain G Q K N F T R budget v r n E a c (M:=dst F T R)
 (res:sup G Q K N F T R budget v r)(typed:derives G(ty Q n E a(sort c))):derives G(ArithmeticReadbackSortGrade.has_grade M c).
Proof.
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))).
 pose(norm:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res typed).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(nn:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed)qb).
 pose(bb:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 typed)qb).
 apply ArithmeticReadbackSortGrade.scoped with(n:=n);[exact(original_model _ _ mm)|].
 eapply(ArithmeticAuxiliaryScope.normal_scope G true _ _ _ _ _ _ n(sort c)(reflexive _ _)(original_model _ _ mm)(original_model _ _ mm)(normal_model _ _ mm)norm).
 eapply(ArithmeticScopeCarrier.head_bound G v);[|exact nn|exact bb].
 eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.scope|].
 eapply transitive;[apply(height_monotone 54 3413);lia|exact(and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.paid res))].
Qed.
End ArithmeticDevelopedBinderDomainNumber.
Print Assumptions ArithmeticDevelopedBinderDomainNumber.at_domain.
