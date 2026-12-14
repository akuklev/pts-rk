(** Extend the offset substitution with its own raw shift table while
    the sort comparison uses the named checker containing the read. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
 EAProofTactics ArithmeticFusedSymbolicOffsetMove ArithmeticFusedSymbolicOffsetMap ArithmeticSortedLookupExtension ArithmeticProjectedSortedLookup ArithmeticScopeSerialization
 ArithmeticTypingOffsetInsertion ArithmeticOffsetSubstitutionCarrier ArithmeticModelCarrier ArithmeticFusedSymbolicReachedSort ArithmeticFusedPathDeclarationHead
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationVariableRank ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationAllocation ArithmeticTypingContext
 ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicTargetWindow ArithmeticCallBounds StructuralCodes
 ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetSetup ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicVariableDepth ArithmeticCapturedBinderRows ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticParallelPassObservation ArithmeticTypedSourcePackets
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticTypedOffsetPrefix ArithmeticPolynomialWorkerScope ArithmeticSortedLookupMap ArithmeticTypingOffsetOrigin ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingLocalConstructors ArithmeticTypedSourceLeafPackets ArithmeticSourceSubstitutionReadbackPrice ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticTypedSourceTransfer ArithmeticSuccessorDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticFusedPathDeclarationHiddenBinder ArithmeticFusedPathDeclarationRawPrice ArithmeticFusedPathDeclarationSquareRows ArithmeticProjectedRawInput ArithmeticTypingOffsetOrigin.
Module ArithmeticFusedResidentBinderOffsets.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort). Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation data:=ArithmeticProjectedBinderBudget.data. Local Abbreviation width:=ArithmeticProjectedBinderBudget.depth.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation. Local Abbreviation src:=ArithmeticProjectedBinderOffsets.origin.
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation ev:=ArithmeticFusedSymbolicOffsetEvidence.evidence. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Abbreviation map0:=ArithmeticFusedSymbolicOffsetRoot.map0.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation val:=ArithmeticProjectedBinderOffsets.value.
Local Abbreviation shifted:=ArithmeticTypingOffsetOrigin.shifted.
Lemma shifted_at G F v n u y (mf:derives G(alloc F(iterate 2471 v)))(su:ArithmeticProjectedRawInput.scoped G n u)
 (nn:derives G(Le n(iterate 1150 v)))(uu:derives G(Le u(iterate 1150 v)))(s:ArithmeticFusedPathDeclarationSquareRows.witness G Shift[Zero;u;y]):
 derives G(shifted F Zero u y).
Proof.
 pose(ms:=ArithmeticTypingOffsetModels.substitution_conditions G F(and_left _ _ _ mf)).
 eapply and_left;eapply(ArithmeticFusedPathDeclarationRawPrice.shift _ _ _ _ _ _ (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ ms)su s).
 eapply transitive;[exact(ArithmeticFusedPathDeclarationRawPrice.shift_space _ _ _ _ nn uu)|].
 rewrite <-iterate_add;eapply transitive;[apply(height_monotone (256+1150)(390+2471));lia|].
 rewrite iterate_add;eapply transitive;[exact(and_left _ _ _ (and_right _ _ _ mf))|].
 eapply transitive;[exact(ArithmeticTypingOffsetModels.source_input_bound _ _ (and_left _ _ _ mf))|exact(ArithmeticOffsetSubstitutionCarrier.source_to_raw _ _ ms)].
Qed.
Definition point G Q P F v (r:nat->term) n k C E u V a b raw h y c cv
 (mq:derives G (conditions Q))(mp:derives G(conditions P))(mf:derives G (alloc F v))(small:derives G (Le (syntax_bound Q)v))
 (source:derives G (src F (r 0)(r 1)(r 2)(r 3)(r 7)(r 8)))
 (age:derives G (depth (r 0) k n))(k0:derives G (Le (Succ k)(width v)))(e0:derives G (Le (xt E b)(width v)))
 (n0:derives G (Le n(data v)))(b0:derives G (Le b(data v)))(prev:derives G (pt Q F r n k C E u V))
 (op:derives G (row P n k u a raw h b))(sh:derives G(ArithmeticTypingOffsetOrigin.shifted F Zero u y))
 (dom:derives G (typed (dst F)n E b (srt c)))(numeric:derives G (num (dst F)c cv)):
 derives G (ev Q F r (Succ n)(Succ k)(xt C a)(xt E b)y).
Proof.
 pose (opposite:=symmetry _ _ _ age).
 assert (typed0:derives G (typed (dst F)(Add(r 0)k)E b(srt c))) by (apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ dom)| |exact (and_right _ _ _ dom)];eqs).
 pose(S0:=ArithmeticTypingOffsetParameters.substitutions F). pose(ms:=ArithmeticTypingOffsetModels.substitution_conditions G F(and_left _ _ _ mf)).
 pose(W:=ArithmeticOffsetSubstitutionSetup.raw_source_bound S0). pose(R:=ArithmeticOffsetSubstitutionSetup.raw_source_table S0).
 pose(p:=ArithmeticProjectedBinderBudget.local G F v(r 0)k E b c cv mf k0 e0(left_equality _ _ _ _ opposite n0)b0 typed0 numeric).
 assert(paid:derives G(ArithmeticProjectedBinderOffsets.local_data F W(data v)(r 0)k E b c cv)).
 {apply and_intro;[exact(and_left _ _ _ p)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ p))|apply and_intro;[apply reflexive|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ p)))]]]. }
 eapply (ArithmeticProjectedBinderOffsets.advance G F (r 0)(r 1)(r 2)(r 3)k E u V(r 7)(r 8)W R(data v)b c cv y);
 [exact (and_left _ _ _ mf)|exact source|exact (and_left _ _ _ prev)|exact paid|exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ ms)|exact sh|].
 intros J f V1 move ss vv jj;rewrite ArithmeticFusedSymbolicOffsetEvidence.ev_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof (move _ mf) as a0;rewrite ArithmeticProjectedBinderBudget.allocation_ren in a0.
 pose proof (move _ mq) as mm;rewrite conditions_rename in mm. pose proof (move _ prev) as pp;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in pp.
 pose proof (move _ op) as rr;rewrite ArithmeticCapturedBinderRows.row_ren in rr.
 pose proof (move _ dom) as dn;rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename in dn.
 pose proof (move _ e0) as eb;pose proof (move _ n0) as nb;pose proof (move _ b0) as bb;unfold width,data in eb,nb,bb;cbn [rename_formula] in eb,nb,bb;
 rewrite !ArithmeticTermTowerBounds.iterate_rename in eb,nb,bb;rewrite ArithmeticBinaryConstructors.binary_rename in eb.
 pose (next:=ArithmeticFusedPathDeclarationHiddenBinder.map_step J (rename_parameters f Q)(rename_parameters f P)(ArithmeticTypingOffsetParameters.rename_parameters f F)(rn f v)(rn f(r 0))(rn f(r 1))(rn f(r 2))(rn f(r 3))
 (rn f k)(rn f E)(rn f u)(rn f V)(rn f C)(rn f a)(rn f b)(rn f raw)(rn f h)(rn f n)V1 a0 mm (move _ small)eb nb bb (and_right _ _ _ dn)(and_left _ _ _ pp)(and_left _ _ _ (and_right _ _ _ pp))ss ltac:(pose proof(move _ mp)as hh;rewrite conditions_rename in hh;exact hh)rr).
 assert (eqn:derives J (Eq (Add(rn f(r 0))(Succ(rn f k)))(Succ(rn f n)))) by (eapply transitivity;[apply arithmetic,addition_successor|apply successor;exact (move _ age)]).
 eapply (ArithmeticFusedSymbolicOffsetEvidence.pack _ _ _ _ _ _ _ _ _ V1);apply and_intro;[exact vv|apply and_intro;[exact next|]].
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ jj))| |exact (and_right _ _ _ (and_left _ _ _ jj))];eqs.
Qed.
End ArithmeticFusedResidentBinderOffsets.
Print Assumptions ArithmeticFusedResidentBinderOffsets.point.
Print Assumptions ArithmeticFusedResidentBinderOffsets.shifted_at.
