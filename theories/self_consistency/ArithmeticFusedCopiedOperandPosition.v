(** The operand used by the first decorated contraction is the first
    ordinary successor of the actual copied argument. The rest of the
    independently selected argument history starts at that very operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticGuardedSweepRemainder ArithmeticSubstitutionCrossModel ArithmeticFusedSymbolicSweepErasure
 ArithmeticFusedSymbolicPlateauSweep ArithmeticFusedSymbolicSelectedFire ArithmeticRetainedRouteSyntax ArithmeticOccurrenceCopyDescent
 ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality ArithmeticLiftedPassProgram ArithmeticParallelPassObservation ArithmeticParallelPassBounds
 ArithmeticTypedSourceParallelContractum ArithmeticFusedMarkedOperandHistory ArithmeticSelectedSourceHistories ArithmeticNormalHistorySyntax
 ArithmeticGuardedSubstitutionSweep ArithmeticParallelPassViewSyntax ArithmeticLambdaWorkerProfile ArithmeticBoundedDigitSubstitution.
Module ArithmeticFusedCopiedOperandPosition.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation obs:=ArithmeticParallelPassObservation.actual.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass. Local Abbreviation hit:=ArithmeticFusedSymbolicSelectedFire.joined.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation lam:=(binary TLam).

Lemma after_copy G p q W R n x U x0 b0 v label y L len k
 (fq:derives G(frame q))(T:derives G(tables p))(M:derives G(model(p 3)(p 2)(Succ(p 3))))
 (mr:derives G(model W R(Succ W)))(copied:derives G(raw W R x U x0))(sweep:derives G(seen p n x0 b0 v label))
 (positive:derives G(Eq len(Succ k)))(arg:derives G(next q n x U L len y)):
 derives G(pre(q 0)(q 5)n v y k).
Proof.
 eapply (ArithmeticGuardedSweepRemainder.selected G q n x U L len k y _ positive arg).
 intros J f m init out sub edge rest;rewrite ArithmeticLambdaWorkerProfile.prefix_rename.
 pose (q1:=ren f q). pose (p1:=ren f p).
 pose (fq1:=ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename):derives J(frame q1)).
 pose (eq0:=ArithmeticSubstitutionCrossModel.unique J (rn f W)(rn f R)(q1 2)(q1 1)Zero(rn f U)(rn f x)(rn f x0)init
   ltac:(lift m mr model_rename)(and_left _ _ _ fq1) ltac:(lift m copied ArithmeticGuardedSubstitutionSweep.raw_ren) sub).
 assert (step:derives J(obs q1(rn f n)(rn f x0)out)).
 { eapply ArithmeticFactTransport.transport;[|exact edge];repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;exact eq0]. }
 pose proof(m _ T)as tp;unfold tables in tp;cbn [rename_formula] in tp;rewrite ArithmeticLiftedPassProgram.model_ren in tp.
 pose (both:=and_intro _ _ _ tp (and_intro _ _ _ ltac:(lift m M model_rename) fq1)).
 pose (same:=ArithmeticFusedSymbolicSweepErasure.agree J p1 q1 (rn f n)(rn f x0)(rn f b0)(rn f v)(rn f label)out both
   ltac:(lift m sweep ArithmeticLiftedPassFunctionality.seen_ren) (or_right _ _ _ step)).
 eapply ex_elim;[exact rest|];unfold shift_formula;rewrite ArithmeticLambdaWorkerProfile.prefix_rename.
 apply (ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ (Var 0)).
 eapply (ArithmeticFusedSymbolicPlateauSweep.rename_history _ (ren S q1) _ (rn S out));
 [apply symmetry;exact (ArithmeticSourceModelWitnesses.under_binder _ _ _ same)|apply eq_reflexivity|eapply and_right;apply here].
Qed.

Lemma endpoint G q n v y k Z (tail0:derives G(pre(q 0)(q 5)n v y k))
 (use:forall J f H,mv G J f->derives J(pos(ren f q)(rn f n)(rn f v)(rn f y)(rn f k)H Zero(rn f y))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply ex_elim;[exact tail0|];unfold shift_formula.
 match goal with |-derives (?F::?D) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G F);pose (h:=and_right _ _ _ (here D F)) end.
 apply (use _ S (Var 0)m);apply and_intro;[exact h|apply and_intro;[apply zero|exact (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h)]].
Qed.

Theorem at_firing G K p n A body weight x xl outer t tag z r left m u a x0 b0 y b v label
 B q srcdom result word len k Z
 (mc:derives G(ArithmeticOccurrenceCopyDescent.models K))(T:derives G(tables(pass p)))(M:derives G(model ((pass p)3)((pass p)2)(Succ((pass p)3))))
 (firing:derives G(hit p K Zero(lam A body)weight x xl outer t tag z n body r left m u a x0 b0 y b v label))
 (fp:derives G(ArithmeticParallelPassBounds.ready B q))(hist0:derives G(ArithmeticSelectedSourceHistories.seen B q n srcdom x(lam A body)len result word))
 (positive:derives G(Eq len(Succ k)))
 (use:forall J f H,mv G J f->derives J(pos(ren f(shared B q))(rn f n)(rn f v)(rn f result)(rn f k)H Zero(rn f result))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply (endpoint G (shared B q)n v result k Z);[|exact use].
 eapply (after_copy G (pass p)(shared B q)(K 0)(K 1)n x(lam A body)x0 b0 v label result word len k).
 - exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fp).
 - exact T.
 - exact M.
 - exact (and_left _ _ _ mc).
 - eapply and_left;do 2 eapply and_right;eapply and_left;exact firing.
 - eapply and_left;eapply and_left;eapply and_right;exact firing.
 - exact positive.
 - exact (and_right _ _ _ hist0).
Qed.
End ArithmeticFusedCopiedOperandPosition.
Print Assumptions ArithmeticFusedCopiedOperandPosition.after_copy.
Print Assumptions ArithmeticFusedCopiedOperandPosition.at_firing.
