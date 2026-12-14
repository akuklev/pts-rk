(** Extract a concrete readback of the component at the actual end of the
    prefix. The standard count is the one purchased at its origin. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticNormalizedFacts ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticWorkerBodyRankOneResult
 ArithmeticFusedPathAnnotation ArithmeticFusedIndexedProductStart ArithmeticFusedIndexedApplicationReplay ArithmeticFusedIndexedApplicationSquare
 ArithmeticFixedStandardReadback ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetCarrier ArithmeticScopePolynomialRecovery ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticDevelopedClassifierNormalPath ArithmeticDevelopedComponentNormal ArithmeticDevelopedComponentRead
 ArithmeticDevelopedComponentReadStep ArithmeticDevelopedComponentReadTravel ArithmeticDevelopedPrefixState ArithmeticDevelopedPrefixAdvance ArithmeticDevelopedPrefixBudget
 ArithmeticDevelopedClassifierOffsets ArithmeticFusedSymbolicVectorCode ArithmeticOffsetShiftProgram ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticReadbackWitness.
Module ArithmeticDevelopedComponentReadback.
Import ArithmeticEquality.ArithmeticEquality ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation sp:=ArithmeticTypingOffsetParameters.standards.
Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation aux:=ArithmeticTypingOffsetParameters.src_aux. Local Abbreviation normal:=ArithmeticFusedPathAnnotation.normal.
Local Abbreviation path:=ArithmeticStandardOffsetSyntax.source. Local Abbreviation read:=ArithmeticReadbackWitness.witness.
Local Abbreviation point:=ArithmeticDevelopedComponentRead.point. Local Abbreviation bank:=ArithmeticDevelopedPrefixState.bank.
Local Abbreviation dep:=ArithmeticDevelopedClassifierNormalPath.depth. Local Abbreviation slot:=ArithmeticDevelopedClassifierNormalPath.slot.
Local Abbreviation node:=ArithmeticFusedIndexedProductStart.node_size. Local Abbreviation sorts:=ArithmeticFusedIndexedProductStart.sort_size.
Local Abbreviation pool w:=(Add w(ArithmeticWorkerBodyRankOneResult.code w)). Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation code:=(ArithmeticFusedSymbolicVectorCode.code 6).
Definition observed q n t j z:=And(normal q n z)(And(path(sp q)n t j z)
 (And(ArithmeticCheckerFacts.fact(ArithmeticTypingOffsetParameters.src_original q)(Succ(low q)) ArithmeticCheckerProgram.Scope[n;t])
 (read(low q)(aux q)n t z))).
Definition terminal G q w j N H V T X D K n t z(m:derives G(bank q w j N H V T X D K))
 (bn:derives G(Le n w))(bt:derives G(Le t w))(p:derives G(point q w N H V T n t j z)):derives G(observed q n t j z).
Proof.
 pose(machine:=and_left _ _ _ m);pose(standard:=ArithmeticTypingOffsetSetup.standard_conditions _ _ machine).
 pose(nf:=and_left _ _ _ (and_left _ _ _ p));pose(run:=and_right _ _ _ p).
 pose(scoped:=ArithmeticStandardOffsetCarrier.source_scope G(sp q)n t j z standard run(ArithmeticFusedPathAnnotation.scope _ _ _ _ machine nf)).
 pose(wp:=ArithmeticAdditionCancellation.extend_right G w(ArithmeticWorkerBodyRankOneResult.code w)).
 pose(np:=transitive _ _ _ _ bn wp);pose(tp:=transitive _ _ _ _ bt wp).
 pose(small:=ArithmeticScopePolynomialRecovery.from_fields G _ _ _ _ (pool w)n t(ArithmeticStandardOffsetCarrier.scope_model _ _ standard)
 (ArithmeticTypingOffsetSetup.source_original _ _ machine)ltac:(field m)scoped np tp).
 pose(price:=ArithmeticFusedIndexedApplicationSquare.price G(pool w)j).
 pose(b:=ArithmeticFixedStandardReadback.tower_bound G _ n t j(transitive _ _ _ _ np price)(transitive _ _ _ _ tp price)(ArithmeticFusedIndexedApplicationSquare.cost_price G(pool w)j)).
 assert(room:derives G(ArithmeticFusedIndexedApplicationSquare.room q(pool w)j))by(field m).
 assert(fit:derives G(Le(ArithmeticFixedStandardReadback.limit n t j)(low q)))by(eapply transitive;[exact b|field room]).
 apply and_intro;[exact nf|apply and_intro;[exact run|apply and_intro;[exact small|]]].
 eapply(ArithmeticFusedIndexedApplicationReplay.recover G q n t j z machine run small nf).
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact fit].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact fit]].
Qed.
Definition initial q w n t j z:=And(normal q n z)(And(path(sp q)n t j z)(And(Le n w)(Le z w))).
Lemma initial_ren q w n t j z f:rename_formula f(initial q w n t j z)=initial(qr f q)(rn f w)(rn f n)(rn f t)(rn f j)(rn f z).
Proof. unfold initial,normal;cbn[rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,ArithmeticStandardOffsetSyntax.source_rename;reflexivity. Qed.
Definition result G n t j target:=forall J f q z,move G J f->derives J(cfg q)->derives J(observed q(rn f n)(rn f t)(rn f j)z)->derives J(rename_formula f target).
Theorem located G c W R O q w j start stop z target
 (mr:derives G(ArithmeticCheckerFacts.model W R(Succ W)))(mo:derives G(ArithmeticOffsetShiftProgram.model W R(Succ W)O(Succ W)))
 (route:derives G(ArithmeticDevelopedClassifierOffsets.path W O(code start)(code stop)))
 (m:derives G(cfg q))(money:derives G(Le(ArithmeticDevelopedPrefixBudget.reserve w j)(low q)))
 (fund:derives G(ArithmeticDevelopedComponentReadStep.extra q w))(budget:derives G(ArithmeticDevelopedComponentReadTravel.budget q W w))
 (seed:derives G(initial q w(dep c(start 0))(start(slot c))j z))
 (bn:derives G(Le(dep c(stop 0))w))(bt:derives G(Le(stop(slot c))w))(go:result G(dep c(stop 0))(stop(slot c))j target):derives G target.
Proof.
 eapply(ArithmeticDevelopedPrefixBudget.acquire G q w j target m money);intros J f H T X D K a paid.
 pose(Q:=qr f q);pose(S:=rr f start);pose(E:=rr f stop);pose(ww:=rn f w);pose(jj:=rn f j).
 pose proof(a _ seed)as seed0;rewrite initial_ren,ArithmeticDevelopedComponentNormal.depth_ren in seed0.
 pose(models:=and_left _ _ _ (and_right _ _ _ paid));pose(machine:=and_left _ _ _ paid).
 pose(shape:=ArithmeticFusedIndexedProductStart.shape J Q ww(dep c(S 0))(rn f z)H T machine ltac:(field models)ltac:(field models)ltac:(field seed0)ltac:(field seed0)ltac:(field seed0)).
 pose(first:=ArithmeticDevelopedComponentRead.store J Q ww(node Q ww)H(sorts Q ww)T(dep c(S 0))(S(slot c))jj(rn f z)
 (and_intro _ _ _ (and_right _ _ _ shape)(and_left _ _ _ (and_right _ _ _ seed0)))).
 assert(history:derives J(ArithmeticDevelopedClassifierOffsets.path(rn f W)(rn f O)(code S)(code E))).
 { pose proof(a _ route)as h;rewrite ArithmeticDevelopedClassifierOffsets.path_ren,!ArithmeticFusedSymbolicVectorCode.code_ren in h;exact h. }
 pose(last:=ArithmeticDevelopedComponentReadTravel.along J c(rn f W)(rn f R)(rn f O)Q ww jj(node Q ww)H(sorts Q ww)T X D K S E
 ltac:(lift a mr ArithmeticCheckerFacts.model_rename)ltac:(lift a mo ArithmeticOffsetShiftProgram.model_rename)paid
 ltac:(lift a fund ArithmeticDevelopedComponentReadStep.extra_ren)ltac:(lift a budget ArithmeticDevelopedComponentReadTravel.budget_ren)history first).
 eapply(ArithmeticDevelopedComponentRead.open_read J Q ww(node Q ww)H(sorts Q ww)T(dep c(E 0))(E(slot c))jj _ last).
 intros L g y b endpoint;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(b _ paid)as bank1;rewrite ArithmeticDevelopedPrefixAdvance.bank_ren in bank1.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ a b).
 pose proof(both _ bt)as bt1.
 assert(depth:derives L(Le(rn g(dep c(E 0)))(rn g ww))).
 { unfold E,rr,ww;rewrite <-ArithmeticDevelopedComponentNormal.depth_ren,!rename_term_comp;exact(both _ bn). }
 assert(term_bound:derives L(Le(rn g(E(slot c)))(rn g ww))).
 { unfold E,rr,ww;rewrite !rename_term_comp;exact bt1. }
 pose proof(terminal L(qr g Q)_ _ _ _ _ _ (rn g X)(rn g D)(rn g K)_ _ y bank1 depth term_bound endpoint)as obs.
 unfold E,rr,jj in obs;rewrite <-ArithmeticDevelopedComponentNormal.depth_ren,!rename_term_comp in obs.
 exact(go L _ (qr g Q)y both(and_left _ _ _ bank1)obs).
Qed.
End ArithmeticDevelopedComponentReadback.
Print Assumptions ArithmeticDevelopedComponentReadback.located.
