(** On the application-free fragment both factors of an actual interchange
    are already normal. The normality of the lifted replacement follows
    from the square's original Shift row, including in the dependent side. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticFusedPathDeclarationSquare ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticTypedSourceTransfer
 ArithmeticNormalShift ArithmeticNormalCallBounds ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticFusedBinderClassifierRows
 ArithmeticBinderSkeletonCertified ArithmeticModelCarrier ArithmeticWorkerBodyAtomicSyntax ArithmeticParallelPassObservation ArithmeticSuccessorDeductions
 ArithmeticFusedHiddenFactorHistories ArithmeticFusedHiddenSweepWindow ArithmeticFusedHiddenRawHistory ArithmeticSourceLocations ArithmeticFusedMarkedFundedGrades ArithmeticTypedSourceParallelContractum ArithmeticCallSyntax ArithmeticDigitBounds ArithmeticParallelRoundResources ArithmeticLambdaWorkerProfile ArithmeticNormalHistoryConstructors.
Module ArithmeticFusedHiddenBinderFactors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure. Local Abbreviation diag:=ArithmeticFusedPathDeclarationSquare.diagram.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source. Local Abbreviation data:=ArithmeticFusedHiddenFactorHistories.input.
Local Abbreviation obs:=ArithmeticFusedMarkedFundedGrades.observed. Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation inst:=ArithmeticTypedModelSyntax.instance. Local Abbreviation scope_head n u:=(invoke Scope[n;u]).
Local Abbreviation normal_head:=ArithmeticNormalCallBounds.both_head.
Local Opaque iterate.

Theorem normal G M W R n k u a B s ar br ur total L L1 Z (mm:derives G(conditions M))(nu:derives G(nf M n u))
 (sq:derives G(diag W R n k u a B s ar br ur total))
 (aa:derives G(Le a L))(pa:derives G(pure L a))(bb:derives G(Le B L1))(pb:derives G(pure L1 B))
 (go:forall J f N,mv G J f->derives J(conditions N)->derives J(nf N(rn f n)(rn f ar))->derives J(nf N(Succ(rn f n))(rn f br))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose(base:=sum[W;syntax_bound M;normal_bound M;scope_head(Succ n)ur;normal_head(Succ n)ur]).
 eapply(ArithmeticSourceModelWitnesses.with_model G base Z);intros J f R0 N0 A E m _ _ _ _ mn.
 pose(N:=inst(rn f base)R0 N0 A E). pose(syn:=ArithmeticTypedModelSyntax.syntax_cover J(rn f base)). pose(aux:=ArithmeticTypedModelSyntax.normal_cover J(rn f base)).
 pose proof(m _ sq)as d;rewrite ArithmeticFusedPathDeclarationSquare.diagram_ren in d.
 pose(mr:=and_left _ _ _ d). pose(cut:=and_left _ _ _ (and_right _ _ _ d)).
 assert(models:derives J(ArithmeticWorkerBodyAtomicSyntax.models N(rn f W)(rn f R))).
 {apply and_intro;[exact mn|apply and_intro;[exact mr|apply(m(Le W base));unfold base;ArithmeticFusedZeroSelection.pick]]. }
 assert(inc:derives J(ArithmeticTypedSourceTransfer.includes(rename_parameters f M)N)).
 { apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;lift m mm conditions_rename|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mn|apply and_intro]];
   eapply transitive;[apply(m(Le(syntax_bound M)base));unfold base;ArithmeticFusedZeroSelection.pick|exact syn|
                       apply(m(Le(normal_bound M)base));unfold base;ArithmeticFusedZeroSelection.pick|exact aux]. }
 pose(unorm:=ArithmeticTypedSourceTransfer.auxiliary J _ N ArithmeticNormalizedProgram.Normal _ inc ltac:(lift m nu ArithmeticHereditaryNormalSyntax.normal_rename)).
 assert(shifted:derives J(nf N(Succ(rn f n))(rn f ur))).
 { eapply(ArithmeticNormalShift.normal_shift J true (normal_bound N)(syntax_bound N)(syntax_table N)(normal_table N)(rn f n)Zero(rn f u)(rn f ur)
   (original_model _ _ mn)(normal_model _ _ mn)unorm).
   - eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[apply(m(Le W base));unfold base;ArithmeticFusedZeroSelection.pick|exact syn]|exact mr|exact(original_model _ _ mn)|field d].
   - assert(b:derives G(Le(scope_head(Succ n)ur)base))by(unfold base;ArithmeticFusedZeroSelection.pick).
     pose proof(m _ b)as z;cbn[rename_formula]in z;rewrite ArithmeticCallSyntax.invoke_rename in z;exact(transitive _ _ _ _ z syn).
   - assert(b:derives G(Le(normal_head(Succ n)ur)base))by(unfold base;ArithmeticFusedZeroSelection.pick).
     pose proof(m _ b)as z;cbn[rename_formula]in z;rewrite ArithmeticNormalCallBounds.both_rename in z;exact(transitive _ _ _ _ z aux). }
 eapply(go J f N m mn).
 - eapply(ArithmeticFusedBinderClassifierRows.certified J N(rn f W)(rn f R)(rn f L)(rn f a)(rn f n)(rn f k)(rn f u)(rn f ar)
   models(m _ aa)ltac:(lift m pa ArithmeticBinderSkeletonCertified.pure_rename)ltac:(field d)unorm ltac:(field d)cut).
 - eapply(ArithmeticFusedBinderClassifierRows.certified J N(rn f W)(rn f R)(rn f L1)(rn f B)(Succ(rn f n))(Succ(rn f k))(rn f ur)(rn f br)
   models(m _ bb)ltac:(lift m pb ArithmeticBinderSkeletonCertified.pure_rename)ltac:(field d)shifted ltac:(field d)(ArithmeticSuccessorDeductions.successor_monotone _ _ _ cut)).
Qed.

Lemma initial G e mid stop grade v q N n x (w:win G e mid stop grade v q)(start:derives G(data v q(digit mid)n x))(mn:derives G(conditions N))(ok:derives G(nf N n x)):
 derives G(obs(shared v q)N n x x Zero).
Proof.
 pose(p:=ArithmeticFusedHiddenSweepWindow.passes w). pose(sz:=transitive _ _ _ _ (and_right _ _ _ start)(ArithmeticFusedHiddenRawHistory.start _ _ _ _ _ _ _ w)).
 pose(xb:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n x)sz).
 apply and_intro;[exact(ArithmeticTypedSourceParallelContractum.shared_model _ _ _ p)|apply and_intro;[exact mn|apply and_intro;[|exact ok]]].
 eapply ArithmeticLambdaWorkerProfile.prefix_value,ArithmeticNormalHistoryConstructors.singleton;exact(transitive _ _ _ _ xb(ArithmeticParallelRoundResources.global_bound _ _)).
Qed.
End ArithmeticFusedHiddenBinderFactors.
Print Assumptions ArithmeticFusedHiddenBinderFactors.normal.
Print Assumptions ArithmeticFusedHiddenBinderFactors.initial.
