(** Consume an original located signed start at its own grade. The caller
    supplies the preceding clock for the chart selected by that start. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticOrderDeductions ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticProjectedNormalSweeps ArithmeticProjectedSweepWindow ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticParallelPassBounds
 ArithmeticTypedSourceParallelContractum ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticCapturedBetaEndpoint ArithmeticCapturedBinderRows
 ArithmeticUniformSweepSite ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedSelectedOperandLookup
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedIndexedEndpoint ArithmeticFusedSelectedIndexedSupply ArithmeticFusedSelectedQuerySource
 ArithmeticDevelopedTreeInclusion ArithmeticDevelopedQueryInclusion ArithmeticDevelopedSourcePolicy ArithmeticDevelopedDeclarationGate
 ArithmeticDevelopedDeclarationLink ArithmeticDevelopedCompactPackage ArithmeticDevelopedBookedRead ArithmeticDevelopedBookedChart
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticDevelopedHistoryClock ArithmeticDevelopedReadTreeBookedRows ArithmeticDevelopedProjectedHistory.
Module ArithmeticDevelopedLocatedGradeClock.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation tbl:=ArithmeticParallelPassBounds.ready. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation permit:=ArithmeticDevelopedDeclarationGate.permit. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line.
Local Abbreviation booked:=ArithmeticDevelopedBookedChart.booked. Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation chart:=ArithmeticFusedSelectedIndexedSupply.observer. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation offer:=ArithmeticDevelopedBookedRead.offer. Local Abbreviation loc:=ArithmeticFusedSelectedIndexedEndpoint.located.
Local Abbreviation fund:=ArithmeticDevelopedCompactPackage.funded. Local Opaque iterate.

Definition preceding G R X v pass n y d:=forall J f Z P w base Q U D V T oh th mark flag,
 let Y:=rx f X in let p:=chart base Q U(cap Y w) in let machine:=sh(dst(rn f v))(act f pass) in
 let policy:=permit Y Z P w base Q U D V T oh th in mv G J f->
 derives J(booked p machine(rn f d)(rn f n)(rn f y)mark Zero flag)->
 derives J(allowed policy p machine)->derives J(good(fixed R)p(rn f n)(rn f y)mark)->
 derives J(line(clocked(fixed R)policy)p(ArithmeticParallelPassBounds.runs(dst(rn f v)))(rn f(pass 4))(rn f d)).

Theorem read R (inside:ArithmeticDevelopedQueryInclusion.included seed R) G K X e mid len v pass n k C V u t y d goal
 (w0:win G e mid len v)(tab:derives G(tbl(dst v)pass))(nn:derives G(Le n(src mid)))(raw:val G(src mid)n k u t y)
 (time:derives G(Le d len))(previous:preceding G R X v pass n y d)(mk:derives G(conditions K))(cash:derives G(fund v K))
 (go:offer G K n k u t y goal)(registered:derives G(ArithmeticDevelopedDeclarationLink.declared(ArithmeticSelectedStampWitness.obs X)n k C V)):
 ArithmeticFusedSelectedIndexedEndpoint.use_at true(loc k C V)G X(sh(dst v)pass)n y d goal.
Proof.
 intros J f control Z P w base Q U D V0 T mark oh th flag more same size;cbn zeta;intros path cost table aux orig current tree law.
 pose(Y:=rx f X);pose(q:=sh(dst(rn f v))(act f pass));pose(p:=chart base Q U(cap Y w)).
 assert(eq:forall i,control i=q i)by(intro i;rewrite same;apply ArithmeticDevelopedBookedRead.control).
 rewrite(ArithmeticDevelopedBookedRead.booked_control _ _ _ _ _ _ _ _ _ eq)in current.
 pose(pol:=permit Y Z P w base Q U D V0 T oh th).
 assert(access:derives J(allowed pol p q)).
 { destruct size as [[at_depth child] [at_index [at_context at_type]]].
   apply(ArithmeticDevelopedDeclarationGate.install J Y Z P w base Q U D V0 T(rn f y)mark(rn f d)oh th Zero flag q path cost table aux orig law).
   - unfold ArithmeticDevelopedSourcePolicy.depth;rewrite child;apply eq_reflexivity.
   - rewrite at_depth,at_index,at_context,at_type;lift more registered ArithmeticDevelopedDeclarationLink.declared_ren. }
 pose(mem:=ArithmeticDevelopedTreeInclusion.transfer J seed R inside _ _ _ _ tree).
 pose(clock:=previous J f Z P w base Q U D V0 T oh th mark flag more current access mem).
 pose(w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w0).
 pose(v1:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more raw);rewrite ArithmeticProjectedNormalSweeps.source_ren in v1.
 pose proof(more _ nn)as n1;cbn[rename_formula]in n1;rewrite ArithmeticProjectedNormalSweeps.source_ren in n1.
 pose proof(more _ tab)as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite iterate_rename in tb.
 pose(cash1:=ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren):derives J(fund(rn f v)(rm f K))).
 pose(room:=ArithmeticDevelopedCompactPackage.raw_syntax_capacity w1 cash1).
 eapply(ArithmeticDevelopedReadTreeBookedRows.at_value J(fixed R)pol p q _ (moved f mid)(rn f len)(rn f v)(act f pass)(rm f K)
   (src(moved f mid))(rn f n)(rn f k)(rn f u)(rn f t)(rn f y)(rn f d)mark Zero flag(rename_formula f goal)
   w1 tb(more _ time)v1(ArithmeticDevelopedProjectedHistory.raw_bound _ _ _ _ _ _ _ n1 v1)current mem clock
   ltac:(lift more mk conditions_rename)cash1 room).
 intros L g script z next _ _ rd;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in rd.
 exact(go L(fun i=>g(f i))script z(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)rd).
Qed.
End ArithmeticDevelopedLocatedGradeClock.
Print Assumptions ArithmeticDevelopedLocatedGradeClock.read.
