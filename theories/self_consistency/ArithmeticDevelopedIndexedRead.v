(** Consume the initially signed classifier on its actual paid pass. The
    remaining rule algebra may inspect the two exact original query books
    at every generated application. *)
From PTSrk.SelfConsistency Require Import EAProofTactics ArithmeticDevelopedDeclarationGate ArithmeticDevelopedDeclarationLink ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticProjectedNormalSweeps ArithmeticProjectedSweepWindow ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories
 ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticCapturedBetaEndpoint
 ArithmeticUniformSweepProvenance ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedSelectedOperandLookup ArithmeticSelectedStampWitness ArithmeticFusedSelectedIndexedEndpoint
 ArithmeticDevelopedTreeInclusion ArithmeticDevelopedFilteredDeadline ArithmeticDevelopedQueryInclusion ArithmeticDevelopedSourcePolicy ArithmeticDevelopedCompactPackage ArithmeticDevelopedBookedRead.
Module ArithmeticDevelopedIndexedRead.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation tbl:=ArithmeticParallelPassBounds.ready.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation permit:=ArithmeticDevelopedSourcePolicy.permission. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules. Local Abbreviation offer:=ArithmeticDevelopedBookedRead.offer.
Local Abbreviation anonymous:=ArithmeticFusedSelectedIndexedEndpoint.anonymous.
Local Abbreviation located:=ArithmeticFusedSelectedIndexedEndpoint.located.
Local Abbreviation addressed:=ArithmeticFusedSelectedIndexedEndpoint.source_address.
Definition permission full key := match key with
 | anonymous => ArithmeticDevelopedSourcePolicy.permission_for full
 | located _ _ _ | addressed _ _ _ _ _ _ _ => ArithmeticDevelopedDeclarationGate.permit
 end.
Definition depth_needed full key := match key with anonymous => full | located _ _ _ | addressed _ _ _ _ _ _ _ => true end.
Definition declaration G X n key : Type := match key with
 | anonymous => unit
 | located k C V | addressed k C V _ _ _ _ => derives G(ArithmeticDevelopedDeclarationLink.declared(ArithmeticSelectedStampWitness.obs X)n k C V)
 end.
Definition rules_at full key R:=forall Y Z P w base Q U D V T oh th,rules(clocked(fixed R)(permission full key Y Z P w base Q U D V T oh th)).
Definition rules_with full:=rules_at full anonymous.
Definition rules_for:=rules_with false.
Definition laws:=rules_for seed.
Definition sites:=forall Y Z P w base Q U D V T oh th,ArithmeticDevelopedFilteredDeadline.sites seed(permit Y Z P w base Q U D V T oh th).
Theorem read_at_address full key R (included:ArithmeticDevelopedQueryInclusion.included seed R) G K X e mid len v pass n k u t y d result (w0:paid G e mid len v)(tables:derives G(tbl(dst v)pass))(nn:derives G(Le n(src mid)))
 (raw:val G(src mid)n k u t y)(deadline:derives G(Le d len))(alg:rules_at full key R)(MK:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))
 (go:offer G K n k u t y result)(registered:declaration G X n key):ArithmeticFusedSelectedIndexedEndpoint.use_at(depth_needed full key)key G X(sh(dst v)pass)n y d result.
Proof.
 intros J f ctrl Z P w base Q U D V T mark oh th flag m same size;cbn zeta;intros path paid0 book aux orig current tree law.
 pose(Y:=ArithmeticSelectedStampWitness.ren f X). pose(q:=sh(dst(rn f v))(act f pass)).
 assert(eq:forall i,ctrl i=q i)by(intro i;rewrite same;apply ArithmeticDevelopedBookedRead.control).
 rewrite(ArithmeticDevelopedBookedRead.booked_control _ _ _ _ _ _ _ _ _ eq)in current.
 pose(win:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m w0).
 pose(value:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m raw);rewrite ArithmeticProjectedNormalSweeps.source_ren in value.
 eapply(ArithmeticDevelopedBookedRead.run J(rename_parameters f K)(fixed R)(permission full key Y Z P w base Q U D V T oh th)_(moved f mid)(rn f len)(rn f v)(act f pass)_(rn f n)(rn f k)(rn f u)(rn f t)(rn f y)(rn f d)mark flag _ win).
 - pose proof(m _ tables)as B;rewrite ArithmeticParallelPassBounds.ready_rename in B;unfold dst in B;rewrite ArithmeticTermTowerBounds.iterate_rename in B;exact B.
 - pose proof(m _ nn)as B;cbn[rename_formula]in B;rewrite ArithmeticProjectedNormalSweeps.source_ren in B;exact B.
 - exact value.
 - exact(m _ deadline).
 - exact current.
 - destruct key as [|idx ctx typ|idx ctx typ dom arg body result_type].
   + exact(ArithmeticDevelopedSourcePolicy.install_for full J Y Z P w base Q U D V T(rn f y)mark(rn f d)oh th Zero flag q path paid0 book aux orig law ltac:(destruct full;[exact(proj2 size)|constructor])).
   + destruct size as [[at_depth child] [at_index [at_context at_type]]].
     apply(ArithmeticDevelopedDeclarationGate.install J Y Z P w base Q U D V T(rn f y)mark(rn f d)oh th Zero flag q path paid0 book aux orig law).
     * unfold ArithmeticDevelopedSourcePolicy.depth;rewrite child;apply eq_reflexivity.
     * rewrite at_depth,at_index,at_context,at_type;lift m registered ArithmeticDevelopedDeclarationLink.declared_ren.
   + destruct size as [[at_depth child] [at_index [at_context [at_type rest]]]].
     apply(ArithmeticDevelopedDeclarationGate.install J Y Z P w base Q U D V T(rn f y)mark(rn f d)oh th Zero flag q path paid0 book aux orig law).
     * unfold ArithmeticDevelopedSourcePolicy.depth;rewrite child;apply eq_reflexivity.
     * rewrite at_depth,at_index,at_context,at_type;lift m registered ArithmeticDevelopedDeclarationLink.declared_ren.
 - exact(ArithmeticDevelopedTreeInclusion.transfer J seed R included _ _ _ _ tree).
 - apply alg.
 - lift m MK conditions_rename.
 - lift m fund ArithmeticDevelopedCompactPackage.funded_ren.
 - intros L g z out more row;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in row;repeat rewrite rename_term_comp in row.
   exact(go L _ z out(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)row).
Qed.
Theorem read_at_depth full R (included:ArithmeticDevelopedQueryInclusion.included seed R) G K X e mid len v pass n k u t y d result (w0:paid G e mid len v)(tables:derives G(tbl(dst v)pass))(nn:derives G(Le n(src mid)))
 (raw:val G(src mid)n k u t y)(deadline:derives G(Le d len))(alg:rules_with full R)(MK:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))
 (go:offer G K n k u t y result):ArithmeticFusedSelectedIndexedEndpoint.use_for full G X(sh(dst v)pass)n y d result.
Proof. exact(read_at_address full anonymous R included G K X e mid len v pass n k u t y d result w0 tables nn raw deadline alg MK fund go tt). Qed.
Definition read_located R included G K X e mid len v pass n k C V u t y d result :=
 read_at_address true (located k C V) R included G K X e mid len v pass n k u t y d result.
Definition read_with:=read_at_depth false.
Definition read_depth:=read_at_depth true.
Theorem read G K X e mid len v pass n k u t y d result (w0:paid G e mid len v)(tables:derives G(tbl(dst v)pass))(nn:derives G(Le n(src mid)))
 (raw:val G(src mid)n k u t y)(deadline:derives G(Le d len))(alg:laws)(MK:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))
 (go:offer G K n k u t y result):ArithmeticFusedSelectedIndexedEndpoint.use G X(sh(dst v)pass)n y d result.
Proof. eapply(read_with seed);[intros J o depth subj mark i j h;exact h|exact w0|exact tables|exact nn|exact raw|exact deadline|exact alg|exact MK|exact fund|exact go]. Qed.
Theorem read_filtered G K X e mid len v pass n k u t y d result (w0:paid G e mid len v)(tables:derives G(tbl(dst v)pass))(nn:derives G(Le n(src mid)))
 (raw:val G(src mid)n k u t y)(deadline:derives G(Le d len))(alg:sites)(MK:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))
 (go:offer G K n k u t y result):ArithmeticFusedSelectedIndexedEndpoint.use G X(sh(dst v)pass)n y d result.
Proof.
 eapply(read_with _ (ArithmeticDevelopedFilteredDeadline.included seed));[exact w0|exact tables|exact nn|exact raw|exact deadline| |exact MK|exact fund|exact go].
 unfold rules_for;intros Y Z P w base Q U D V T oh th;eapply ArithmeticDevelopedFilteredDeadline.assemble;apply alg.
Qed.
End ArithmeticDevelopedIndexedRead.
Print Assumptions ArithmeticDevelopedIndexedRead.read.
Print Assumptions ArithmeticDevelopedIndexedRead.read_depth.
Print Assumptions ArithmeticDevelopedIndexedRead.read_located.
