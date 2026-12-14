(** A proper constructor child of a booked product cannot be reached by
    tracking the whole product along the registered offset/pass relation. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticOrderDeductions ArithmeticTreeDeductions ArithmeticRankedRedexProgram ArithmeticRankedCompactRows
 ArithmeticUniformRankedNodes ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedClassifierFiring ArithmeticDevelopedQueryPath
 ArithmeticDevelopedBookedChart ArithmeticDevelopedApplicationOrigin ArithmeticDevelopedRegisteredLeaf.
Module ArithmeticDevelopedClassifierBookedChild.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation Q:=(ArithmeticFusedOccurrenceCopyShiftQuery.motive ClassifierCopyBranches.grant).
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Theorem proper_product_argument G pol p q limit n raw mark flag d old s out U
 (booking:derives G(ArithmeticDevelopedBookedChart.booked p q limit n raw mark Zero flag))
 (site:ArithmeticUniformSweepSite.site G(ArithmeticFusedOccurrenceCopyPolicy.observed Q pol)p q d(ArithmeticRankedRedexProgram.Application old)s out)
 (form:derives G(Eq raw(binary TPi U(app s)))):
 derives G(And(Le(Succ(app s))raw)(Not(ArithmeticDevelopedQueryPath.path p(key n raw mark)(key(s 1)(app s)(label s))))).
Proof.
 apply and_intro.
 - eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact form|apply ArithmeticBinaryConstructors.second_bound].
 - apply imp_intro.
   pose(route:=ArithmeticDevelopedQueryPath.path p(key n raw mark)(key(s 1)(app s)(label s))).
   pose(lift:=fun A (h:derives G A)=>under G route A h).
   pose(data:=and_right _ _ _ booking).
   pose(sr:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)))).
   pose(er:=and_left _ _ _ (ArithmeticUniformSweepSite.parent site)).
   pose(a:=ArithmeticRankedCompactRows.field G(pars p)limit n raw mark Zero flag).
   pose(b:=ArithmeticRankedCompactRows.field G(pars p)(s 0)(s 1)(app s)(label s)(s 10)Zero).
   pose(start:=pair(pair(lift _ (a 1 sr))(lift _ (a 2 sr)))(lift _ (a 3 sr))).
   pose(stop:=pair(pair(lift _ (b 1 er))(lift _ (b 2 er)))(lift _ (b 3 er))).
   pose(root:=ArithmeticDevelopedApplicationOrigin.reflect _ p q n raw mark (s 1)(app s)(label s)
     (lift _ (and_left _ _ _ booking))start stop(here G route)
     (ArithmeticFusedOccurrenceCopyHead.shape_at _ false(app s)(s 2)(s 3)(eq_reflexivity _ _))).
   eapply(ArithmeticDevelopedRegisteredLeaf.split_head _ false raw Bot root);intros J f x y more same.
   pose proof(more _ (lift _ form))as pi0;cbn[rename_formula]in pi0;rewrite ArithmeticBinaryConstructors.binary_rename in pi0.
   eapply ArithmeticTreeDeductions.unary_distinct;[|exact(transitivity _ _ _ _ (symmetry _ _ _ pi0)same)];discriminate.
Qed.
End ArithmeticDevelopedClassifierBookedChild.
Print Assumptions ArithmeticDevelopedClassifierBookedChild.proper_product_argument.
