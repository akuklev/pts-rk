(** A sweep of the copied argument induces a development of its actual
    dependent classifier. Retain the counted product head and both
    component paths within the original application's read script. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticLiftedPassConstructors ArithmeticProjectedRawInput
 ArithmeticDevelopedCallerScopes ArithmeticFusedPathDeclarationNeutralSquare ArithmeticLiftedPassProgram ArithmeticLiftedPassFunctionality ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedSymbolicClassifierHead
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicFiringProduct ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicDevelopedHead
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticDevelopedCallerSweep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation pi:=(binary TPi).
Local Abbreviation step:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Theorem at_argument G p n arg mark v out cod total dom body price M A H S R N K T j result
 (t:derives G(tables p))(model0:derives G(model(p 3)(p 2)(Succ(p 3))))(sweep:derives G(seen p n arg mark v out))
 (sa:sc G n arg)(sb:sc G(Succ n)cod)(before:wit G Substitute[Zero;arg;cod;total])
 (chain:derives G(ArithmeticStandardChainSyntax.chain M A H S R N K T))(cost:derives G(Le j price))(walk:derives G(ArithmeticStandardProgram.fact S T n total j(pi dom body)))
 (go:forall J f next,mv G J f->step J(rn f n)(rn f cod)(rn f v)(rn f total)next->
 exposed J(rn f n)(rn f total)next(rn f dom)(rn f body)(rn f price)->derives J(rename_formula f result)):derives G result.
Proof.
 destruct before as [W [U [mr sub]]].
 eapply(ArithmeticFusedSymbolicClassifierAdvance.from_sweep G p W U n cod arg mark v out total result t model0 sweep mr sub sb sa).
 intros J f next m advance.
 eapply(ArithmeticFusedSymbolicClassifierHead.from_walk J(rn f M)(rn f A)(rn f H)(rn f S)(rn f R)(rn f N)(rn f K)(rn f T)(rn f n)(rn f total)(rn f j)(rn f dom)(rn f body)(rn f price)(rename_formula f result));
 [lift m chain ArithmeticStandardChainSyntax.chain_rename|exact(m _ cost)|pose proof(m _ walk)as h;rewrite ArithmeticStandardProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in h;exact h|].
 intros L g more head.
 pose(edge:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ more advance).
 eapply(ArithmeticFusedSymbolicResidualProduct.selected ArithmeticFusedSymbolicDevelopedHead.single L _ _ _ _ _ _ _ _ _ edge head).
 intros D f1 ext residual.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in residual.
 pose(actual:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ ext edge).
 clearbody actual;repeat rewrite rename_term_comp in actual.
 exact(go D _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)ext)actual residual).
Qed.
Theorem at_copied_argument G p n arg mark v out cod total dom body price M A H S R N K T j result
 (t:derives G(tables p))(model0:derives G(model(p 3)(p 2)(Succ(p 3))))(sweep:derives G(seen p n arg mark v out))
 (scopes:ArithmeticDevelopedCallerScopes.supply G n arg cod)(before:wit G Substitute[Zero;arg;cod;total])
 (chain:derives G(ArithmeticStandardChainSyntax.chain M A H S R N K T))(cost:derives G(Le j price))(walk:derives G(ArithmeticStandardProgram.fact S T n total j(pi dom body)))
 (go:forall J f next,mv G J f->step J(rn f n)(rn f cod)(rn f v)(rn f total)next->
 exposed J(rn f n)(rn f total)next(rn f dom)(rn f body)(rn f price)->derives J(rename_formula f result)):derives G result.
Proof.
 eapply(scopes result);intros J f m sa sb.
 pose(q:=ArithmeticSuperdevelopmentSubstitutionInduction.ren f p).
 pose proof(m _ t)as tabs;unfold tables in tabs;rewrite ArithmeticLiftedPassProgram.model_ren in tabs.
 pose(raw:=ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ m before).
 eapply(at_argument J q(rn f n)(rn f arg)(rn f mark)(rn f v)(rn f out)(rn f cod)(rn f total)(rn f dom)(rn f body)(rn f price)
 (rn f M)(rn f A)(rn f H)(rn f S)(rn f R)(rn f N)(rn f K)(rn f T)(rn f j)(rename_formula f result));
 [exact tabs|lift m model0 model_rename|lift m sweep ArithmeticLiftedPassFunctionality.seen_ren|exact sa|exact sb|exact raw|lift m chain ArithmeticStandardChainSyntax.chain_rename|exact(m _ cost)|
 pose proof(m _ walk)as h;rewrite ArithmeticStandardProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in h;exact h|].
 intros L g next more edge site;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in edge;repeat rewrite rename_term_comp in site.
 exact(go L _ next(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)edge site).
Qed.
End ArithmeticDevelopedCallerSweep.
Print Assumptions ArithmeticDevelopedCallerSweep.at_argument.
Print Assumptions ArithmeticDevelopedCallerSweep.at_copied_argument.
