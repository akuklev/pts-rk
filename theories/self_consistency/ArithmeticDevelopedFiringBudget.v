(** Any registered application that changes to a lambda is paid from
    the original operand's grade, across the entire signed function spine. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage ArithmeticSelectedLambdaComparison ArithmeticHereditaryNormalSetup
 ArithmeticFusedCopiedSpineGrade ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTree
 ArithmeticRankedRedexCases ArithmeticDigitBounds ArithmeticMaximumFunctionality ArithmeticTypedProductGrades ArithmeticDevelopedFiringApplication ArithmeticDevelopedInertPath
 ArithmeticDevelopedOriginMaximum ArithmeticDevelopedStampedBudget ArithmeticDevelopedLexicalSpineBudget ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedPathInvariant ArithmeticDevelopedFiringOrigin ArithmeticUniformStampObservers ArithmeticLiftedPassRows ArithmeticLiftedPassStorage.
Module ArithmeticDevelopedFiringBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation facts:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point.
Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation limit:=ArithmeticFusedOccurrenceCopySpineDemand.carrier. Local Abbreviation cap:=ArithmeticFusedCopiedSpineGrade.carrier.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation prices:=ArithmeticTypedProductGrades.bounds.
Definition settings X Z (w p s:nat->term) k:=
 match k with
 | 0=>Z | 1=>s 0 | 2=>s 1 | 3=>s 3 | 4=>s 5 | 5=>w 6
 | 6=>w 8 | 7=>w 9 | 8=>w 10 | 9=>w 11
 | 20=>w 7 | 21=>limit p | 22=>ArithmeticSelectedStampWitness.selections X
 | 23=>ArithmeticSelectedStampStorage.size(obs X) | _=>Zero end.
Theorem at_origin G X Z P w Q U D V T oh th p q s n t l u a i j
 (allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(code n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (b:bounds G p n t l)(app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u)):
 derives G(And(Le(s 16)(w 7))(prices i j(w 7))).
Proof.
 pose(e:=settings X Z w p s).
 pose(head:=ArithmeticDevelopedFiringApplication.source G X Z P w Q U D V T oh th p q s n t l u a i j allow hit mp r op b app0 non lam).
 pose(max0:=ArithmeticDevelopedOriginMaximum.at_return G X Z P w Q U D V T oh th p q s n t l u a i j allow hit mp r op b app0 non lam).
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ hit))).
 pose(pos:=and_right _ _ _ (and_left _ _ _ data)).
 pose(lim:=and_left _ _ _ (and_right _ _ _ hit)).
 assert(initial:bounds G p(s 4)(s 8)(s 9))by(repeat split;field lim).
 assert(tab:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field allow).
 pose(got:=ArithmeticDevelopedLexicalSpineBudget.through G X e(s 6)(binary TPi(s 10)(s 11))(s 7)(s 8)(s 9)
 ltac:(field allow)(and_left _ _ _ tab)(and_left _ _ _ (and_right _ _ _ tab))ltac:(field allow)(and_right _ _ _ (and_right _ _ _ tab))head
 (and_left _ _ _ (and_right _ _ _ data))(and_right _ _ _ (and_right _ _ _ pos))(and_left _ _ _ (and_right _ _ _ pos))).
 pose(excl:=ArithmeticDevelopedInertPath.excludes G p q(cap e)(s 4)(s 8)(s 9)n t l u a r(ArithmeticDigitBounds.extend_left G(w 8)(limit p))initial b(and_right _ _ _ (and_right _ _ _ hit))op lam).
 assert(paid:derives G(Le(s 16)(w 7))).
 { eapply or_elim;[exact got|apply false_elim;exact(imp_elim _ _ _ (under _ _ _ excl)(here _ _))|].
   eapply(ArithmeticDevelopedStampedBudget.app_label _ (src X)Zero(s 0)(s 6)(s 7)(s 16)(s 17)(w 7));
   [apply under;exact(and_left _ _ _ tab)|apply under;field(and_right _ _ _ data)|apply under;exact head|apply here]. }
 pose(view:=ArithmeticMaximumFunctionality.maximum_view G _ _ _ (Succ i)j(s 16)
 (ArithmeticHereditaryNormalSetup.original_model G(obs X)ltac:(field allow))max0).
 apply and_intro;[exact paid|apply and_intro;eapply transitive;[exact(and_left _ _ _ view)|exact paid|exact(and_left _ _ _ (and_right _ _ _ view))|exact paid]].
Qed.
End ArithmeticDevelopedFiringBudget.
Print Assumptions ArithmeticDevelopedFiringBudget.at_origin.
