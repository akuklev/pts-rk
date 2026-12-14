(** Before selecting a caller, certify the exact declaration that its
    variable will look up, including the weakening of its classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetOrigin ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedPathDeclarationHead
 ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationLookupProvider ArithmeticFusedPathDeclarationSelected
 ArithmeticFusedPathDeclarationSelectedSpine ArithmeticDevelopedDomainGap ArithmeticDevelopedDeclarationLink ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRetainedDeclaration.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis.
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation declared:=ArithmeticDevelopedDeclarationLink.declared.
Theorem at_point G Q F T A v r p q root s D C V
 (base:basis G Q F T A(wide v)v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V)):
 derives G(declared(dst F T A)(s 0)(s 2)(s 1)V).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationHead.ready base);pose(st:=and_left _ _ _ (ArithmeticFusedPathDeclarationHead.physical base)).
 pose(sub0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))))).
 pose(cut:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 3;s 4;s 6]0 sub0)).
 pose(fit:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ rd cut)).
 pose(scope:=ArithmeticFusedPathDeclarationSelected.scope_root _ _ _ _ _ _ _ rd).
 pose(machine:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))).
 pose(lo:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ point))).
 eapply(ArithmeticFusedPathDeclarationLookupProvider.provide G Q F T A v r p q root s D C _ base);intros J f K Y more mk size lookup hi.
 rewrite ArithmeticDevelopedDeclarationLink.declared_ren.
 pose(b:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ more base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in b.
 pose(sorted:=ArithmeticFusedPathDeclarationSelectedSpine.formed _ _ _ _ _ _ _ _ _ _ _ _ _ K Y b mk size lookup hi).
 pose(link:=ArithmeticDevelopedDomainGap.capture J(rf f F)(rn f(r 0))(rn f(s 2))(rn f(r 3))(rn f V)Y
 ltac:(lift more machine ArithmeticTypingOffsetSetup.conditions_rename)(more _ fit)
 ltac:(lift more scope ArithmeticTypingOffsetOrigin.type_scope_rename)ltac:(lift more lo ArithmeticTypingOffsetOrigin.offset_rename)hi).
 eapply(ArithmeticDevelopedDeclarationLink.pack J _ _ _ _ _ Y(rn f(r 7)));apply and_intro;[exact(and_left _ _ _ sorted)|apply and_intro;[exact(and_right _ _ _ sorted)|exact link]].
Qed.
End ArithmeticDevelopedRetainedDeclaration.
Print Assumptions ArithmeticDevelopedRetainedDeclaration.at_point.
