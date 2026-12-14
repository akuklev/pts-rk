(** Read a returned lambda's dependent classifier at its domain grade.
    The fresh declaration and original lookup come from product formation. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerProgram ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticSourceLocations ArithmeticSourceModelWitnesses
 ArithmeticHereditaryNormalSetup ArithmeticFusedRetainedCalleeFormation ArithmeticFusedCompactVariableOrigin
 ArithmeticProjectedSweepWindow ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticProjectedNormalSweeps
 ArithmeticParallelPassBounds ArithmeticTermTowerBounds ArithmeticDevelopedPhysicalOperandJoint
 ArithmeticDevelopedPhysicalOperandPredecessor ArithmeticDevelopedCompactPackage ArithmeticDevelopedLocatedGradeClock
 ArithmeticDevelopedHistoryClock ArithmeticDevelopedQueryInclusion ArithmeticFusedSelectedOperandLookup.

Module ArithmeticDevelopedDomainGradeClock.
Import StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation form:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation seen:=ArithmeticDevelopedPhysicalOperandPredecessor.observed.
Local Abbreviation prev:=ArithmeticDevelopedLocatedGradeClock.preceding.
Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.

Definition clocks G R v pass n raw i:=forall J f X,mv G J f->
 prev J R X(rn f v)(act f pass)(rn f n)(rn f raw)(rn f i).

Lemma at_zero G R v pass n raw i (equal:derives G(Eq i Zero)):clocks G R v pass n raw i.
Proof.
 intros J f X more L g Z P w base Q U D V T oh th mark flag;cbn zeta;intros next booked policy tree.
 match goal with |- derives _ (ArithmeticDevelopedHistoryClock.line ?A ?p ?V ?Q ?d) =>
   pose proof(eq_subst L Zero d (ArithmeticDevelopedHistoryClock.property A p V Q))as transport;
   rewrite !ArithmeticDevelopedHistoryClock.inst_line in transport;
   apply transport;[apply symmetry;exact(next _ (more _ equal))|apply ArithmeticDevelopedHistoryClock.base] end.
Qed.

Theorem classifier R (inside:ArithmeticDevelopedQueryInclusion.included seed R) G K P e mid len v pass n D A t C z ca i cb j L body raw
 (model:derives G(conditions P))(formation:derives G(form P n D A t C ca i cb j))(endpoint:derives G(typed P n D z A))
 (literal:derives G(Eq z(binary TLam L body)))(deadline:derives G(Le i len))
 (scope:ArithmeticProjectedRawInput.scoped G n z)(value:ArithmeticProjectedRawInput.value G(src mid)n Zero z C raw)
 (window:ArithmeticProjectedSweepWindow.paid G e mid len v)(tables:derives G(ArithmeticParallelPassBounds.ready(dst v)pass))
 (depth:derives G(Le n(src mid)))(previous:clocks G R v pass n raw i)
 (mk:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K)):
 derives G(seen K n z C raw).
Proof.
 eapply(ArithmeticDevelopedPhysicalOperandJoint.classifier_from G K P mid v pass n D A t C z ca i cb j L body raw model formation endpoint literal scope value tables).
 intros J f X more link.
 eapply(ArithmeticDevelopedLocatedGradeClock.read R inside J(rename_parameters f K)X _ (moved f mid)(rn f len)(rn f v)(act f pass)
  (rn f n)Zero(binary GExtend(rn f D)(rn f A))(rn f A)(rn f z)(rn f C)(rn f raw)(rn f i)).
 - exact(ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window).
 - pose proof(more _ tables)as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite ArithmeticTermTowerBounds.iterate_rename in tb;exact tb.
 - pose proof(more _ depth)as fits;cbn[rename_formula]in fits;rewrite ArithmeticProjectedNormalSweeps.source_ren in fits;exact fits.
 - pose(val:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more value);rewrite ArithmeticProjectedNormalSweeps.source_ren in val;exact val.
 - exact(more _ deadline).
 - exact(previous J f X more).
 - pose proof(more _ mk)as model0;rewrite conditions_rename in model0;exact model0.
 - pose proof(more _ fund)as paid;rewrite ArithmeticDevelopedCompactPackage.funded_ren in paid;exact paid.
 - intros H g script y next rd;rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
   exact(ArithmeticDevelopedPhysicalOperandPredecessor.pack _ _ _ _ _ _ _ _ rd).
 - exact link.
Qed.
End ArithmeticDevelopedDomainGradeClock.
Print Assumptions ArithmeticDevelopedDomainGradeClock.at_zero.
Print Assumptions ArithmeticDevelopedDomainGradeClock.classifier.
