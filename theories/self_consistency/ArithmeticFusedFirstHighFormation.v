(** The complete initial segment below grade two. A signed lambda of
    grade two can call the unrestricted lower rows in an exposed domain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFusedSortGradeInduction ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticSourceModelWitnesses ArithmeticInductionSyntax
 ArithmeticFusedRetainedSortDescent ArithmeticFusedRetainedPaidReturn ArithmeticFusedCompactVariableOrigin ArithmeticWorkerBodyLabelledLambda ArithmeticFusedSelectedProductFrame ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticFusedMarkedCallerReturn ArithmeticRankedLookupInterfaces ArithmeticTypedSourcePackets
 ArithmeticQuantifierBlocks.
Module ArithmeticFusedFirstHighFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one).
Local Abbreviation line:=ArithmeticFusedSortGradeInduction.line. Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar). Local Abbreviation xt:=(binary GExtend).

Lemma low G M i (mm:derives G(conditions M))(small:derives G(Le i one)):derives G(line M i).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?A::?C) _=>pose(m:=fun T (h:derives G T)=>under _ A _
  (ArithmeticBoundedQuantifierBlocks.push 13(ArithmeticFusedSortGradeInduction.width M)G T h));pose(dat:=here C A)end.
 eapply(ArithmeticFusedSortGradeInduction.guarded _ (up_parameters 13 M)(ArithmeticClauseFormula.up 13 i)Var);[|exact dat|].
 - pose proof(m _ mm)as cfg;unfold ArithmeticQuantifierBlocks.raise in cfg;rewrite conditions_rename in cfg;exact cfg.
 - apply imp_intro,under;exact(m _ small).
Qed.

Theorem prefix G M k (mm:derives G(conditions M))(grade:derives G(Le k two)):derives G(prior M k).
Proof.
 unfold prior,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro.
 eapply(low _ (rename_parameters S M)(Var 0)).
 - apply under,under;pose proof(renaming _ _ S mm)as cfg;rewrite conditions_rename in cfg;exact cfg.
 - eapply ArithmeticDiscreteOrder.reflects,transitive;[apply here|apply under,under;exact(renaming _ _ S grade)].
Qed.

Theorem retained G X table m E u V0 name k U body V ca i cb j g al bl height M n D y A t B F c cv d dv
 (mark:derives G(ArithmeticFusedSelectedProductFrame.functional X table m E u V0 name k U body V ca i cb j g al bl height))
 (grade:derives G(Le k two))(mm:derives G(conditions M))
 (returned:derives G(ArithmeticFusedRetainedPaidReturn.returned M n D y A t B F(unary TSort c)ca i cb j))
 (arg:derives G(ArithmeticFusedCompactVariableOrigin.typed M n D y A))(seen:derives G(ArithmeticWorkerBodyLabelledLambda.sorted M n D F d dv))
 (num:derives G(ArithmeticTypedSourcePackets.nat_value M c cv)):derives G(And(Eq c d)(Eq cv dv)).
Proof. exact(ArithmeticFusedRetainedSortDescent.marked G X table m E u V0 name k U body V ca i cb j g al bl height M n D y A t B F c cv d dv
  mark (prefix _ _ _ mm grade) mm returned arg seen num). Qed.
End ArithmeticFusedFirstHighFormation.
Print Assumptions ArithmeticFusedFirstHighFormation.prefix.
Print Assumptions ArithmeticFusedFirstHighFormation.retained.
