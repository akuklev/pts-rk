(** Recover the normality of a physical read in the allocated destination.
    Only the depth and the returned value enter the destination bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTermTowerBounds ArithmeticPolynomialWorkerScope
 ArithmeticRawNormalRecoverySyntax ArithmeticRawNormalRecovery ArithmeticFusedDomainQuotation ArithmeticSourceTypedEndpoint ArithmeticFusedZeroBinderPrice
 ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticReadbackNormalTransport ArithmeticNormalCarrier ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses
 ArithmeticTypedModelSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticFusedCalleeReadNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation small:=ArithmeticFusedDomainQuotation.small. Local Abbreviation cap:=ArithmeticPolynomialWorkerScope.capacity.
Local Opaque iterate.
Lemma small_sub v f:subst_term f(small v)=small(subst_term f v).
Proof. unfold small,ArithmeticFusedDomainQuotation.small;rewrite ArithmeticRawNormalRecoverySyntax.limit_subst,ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.

Lemma recover G P M v n t (mp:derives G(conditions P))(mm:derives G(conditions M))(bs:derives G(Le(iterate 128 v)(syntax_bound M)))
 (bn:derives G(Le(iterate 128 v)(normal_bound M)))(nn:derives G(Le n v))(tt0:derives G(Le t v))(old:derives G(nf P n t)):derives G(nf M n t).
Proof.
 pose(rm:=original_model _ _ mm).
 eapply(ArithmeticRawNormalRecovery.recover G true (normal_bound P)(syntax_table P)(Succ(syntax_bound P))(normal_table P)
 (syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)(invoke Scope[v;v])n t (normal_model _ _ mp)rm(normal_model _ _ mm)).
 - change(derives G(Le(small v)(normal_bound M))).
   eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one _ _ small_sub eq_refl G v v(reflexive _ _))|].
   eapply transitive;[apply(height_monotone _ 128);vm_compute;lia|exact bn].
 - exact old.
 - eapply(ArithmeticPolynomialWorkerScope.from_normal G P v _ _ n t mp rm);[|exact nn|exact tt0|exact old].
   eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticPolynomialWorkerScope.capacity_subst ArithmeticSourceTypedEndpoint.scope_height G v v(reflexive _ _))|].
   eapply transitive;[apply(height_monotone 83 128);lia|exact bs].
 - apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[exact nn|apply ArithmeticStructuralCallBounds.pair_monotone;[exact tt0|apply reflexive]]].
Qed.

Theorem from_read G P M v n t h z (mp:derives G(conditions P))(mm:derives G(conditions M))
 (bs:derives G(Le(iterate 128 v)(syntax_bound M)))(bn:derives G(Le(iterate 128 v)(normal_bound M)))
 (nn:derives G(Le n v))(zz:derives G(Le z v))(rd:derives G(read P n t h z)):derives G(nf M n z).
Proof.
 pose(w:=Add(syntax_bound P)(ArithmeticNormalCarrier.limit(normal_bound P))).
 eapply(ArithmeticSourceModelWitnesses.with_model G w);intros J f R N T A m _ _ _ _ cfg;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose(Q:=ArithmeticTypedModelSyntax.instance(rn f w)R N T A).
 pose(p:=ltac:(lift m mp conditions_rename):derives J(conditions(rename_parameters f P))).
 eapply(recover J Q(rename_parameters f M)(rn f v)(rn f n)(rn f z)cfg ltac:(lift m mm conditions_rename)).
 - pose proof(m _ bs)as bound;cbn[rename_formula]in bound;rewrite iterate_rename in bound;exact bound.
 - pose proof(m _ bn)as bound;cbn[rename_formula]in bound;rewrite iterate_rename in bound;exact bound.
 - exact(m _ nn).
 - exact(m _ zz).
 - eapply(ArithmeticReadbackNormalTransport.readback_normal J true);[| |exact(original_model _ _ p)|exact(original_model _ _ cfg)|
    exact(normal_model _ _ p)|exact(normal_model _ _ cfg)|lift m rd ArithmeticTypedSourcePackets.read_rename].
   + eapply transitive;[exact(m _ (ArithmeticAdditionCancellation.extend_right G (syntax_bound P)(ArithmeticNormalCarrier.limit(normal_bound P))))|apply ArithmeticTypedModelSyntax.syntax_cover].
   + eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover].
     pose proof(m _ (ArithmeticDigitBounds.extend_left G(syntax_bound P)(ArithmeticNormalCarrier.limit(normal_bound P))))as lim;
       cbn[rename_formula rename_term]in lim;rewrite ArithmeticNormalCarrier.limit_rename in lim;exact lim.
Qed.
End ArithmeticFusedCalleeReadNormal.
Print Assumptions ArithmeticFusedCalleeReadNormal.from_read.
