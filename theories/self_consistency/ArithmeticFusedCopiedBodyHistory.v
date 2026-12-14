(** Extract a body firing from the independently swept original operator.
    The callee uses the operand produced by the decorated pass, which can
    still reduce. Both the raw body and its residual history are witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDomainSyntax ArithmeticFactTransport ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassObservation ArithmeticParallelPassEffect
 ArithmeticParallelPassNodeAgreement ArithmeticParallelPassNodeView ArithmeticTypedSourceParallelContractum ArithmeticGreedyClassifierGrades
 ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality ArithmeticLiftedPassProgram ArithmeticFusedSymbolicSweepErasure ArithmeticGuardedSweepRemainder
 ArithmeticSubstitutionCrossModel ArithmeticGuardedSubstitutionSweep ArithmeticReadbackParallelNode ArithmeticCapturedArgumentEndpoint ArithmeticNormalHistorySyntax
 ArithmeticLambdaWorkerProfile ArithmeticSelectedSourceHistories ArithmeticFusedSymbolicSelectedFire ArithmeticRetainedRouteSyntax ArithmeticOccurrenceCopyDescent
 ArithmeticParallelPassBounds ArithmeticParallelPassViewSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticDiscreteOrder.
Module ArithmeticFusedCopiedBodyHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation obs:=ArithmeticParallelPassObservation.actual. Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation ready:=ArithmeticFusedSymbolicSweepErasure.prepared. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation src:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation hit:=ArithmeticFusedSymbolicSelectedFire.joined.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Lemma contract G P p q n A t x l v lab out (mp:derives G(conditions P))(cfg:derives G(ready p q))
 (fn:derives G(nf P n(lam A t)))(arg:derives G(seen p n x l v lab))(con:derives G(obs q n(app(lam A t)x)out)):
 derives G(sub q t v out).
Proof.
 pose(fq:=and_right _ _ _ (and_right _ _ _ cfg)).
 eapply (ArithmeticParallelPassNodeAgreement.open_view G q ArithmeticBinaryConstructors.AppNode n (lam A t)x out _
   (ArithmeticParallelPassNodeView.node G q ArithmeticBinaryConstructors.AppNode n (lam A t) x out fq (or_right _ _ _ con))).
 intros J f m u y parts;rewrite ArithmeticParallelPassViewSyntax.contracted_rename.
 pose(cfg1:=ltac:(lift m cfg ArithmeticFusedSymbolicSweepErasure.prepared_ren):derives J(ready (ren f p)(ren f q))).
 pose (v0:=ArithmeticFusedSymbolicSweepErasure.agree J (ren f p)(ren f q)(rn f n)(rn f x)(rn f l)(rn f v)(rn f lab)y cfg1
   ltac:(lift m arg ArithmeticLiftedPassFunctionality.seen_ren)(and_left _ _ _ (and_right _ _ _ parts))).
 pose proof(m _ fn)as nf1;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nf1.
 eapply (ArithmeticGreedyClassifierGrades.with_normal J (rename_parameters f P)(rn f n)(lam(rn f A)(rn f t))_
   ltac:(lift m mp conditions_rename)nf1).
 intros K g h more mh fixed;rewrite ArithmeticParallelPassViewSyntax.contracted_rename.
 pose (q1:=ren g(ren f q)).
 pose proof(more _ (and_left _ _ _ parts))as head;rewrite ArithmeticParallelPassObservation.obs_rename,!ArithmeticBinaryConstructors.binary_rename in head.
 pose proof (more _ (and_right _ _ _ (and_right _ _ _ parts)))as effect;rewrite ArithmeticParallelPassViewSyntax.effect_rename in effect.
 pose proof (more _ (m _ fq)) as fq1;rewrite !ArithmeticParallelPassObservation.frame_rename in fq1.
 rewrite ArithmeticBinaryConstructors.binary_rename in fixed.
 pose (same:=ArithmeticTypedSourceParallelContractum.same_value K h q1 _ _ _ mh fq1 fixed head).
 eapply (ArithmeticTypedSourceParallelContractum.from_effect K q1 (rn g(rn f A))).
 eapply ArithmeticParallelPassEffect.transport;[exact same|apply symmetry;exact (more _ v0)|exact effect].
Qed.

Theorem within G P p q W R n A t c x x0 l v lab original final L len k Z
 (mp:derives G(conditions P))(cfg:derives G(ready p q))(fn:derives G(nf P n(lam A t)))
 (mat:derives G(model W R(Succ W)))(copied:derives G(raw W R (app(var c)x)(lam A t)original))
 (image:derives G(Eq original (app(lam A t)x0)))(arg:derives G(seen p n x0 l v lab))
 (positive:derives G(Eq len(Succ k)))(operator:derives G(next q n (app(var c)x)(lam A t)L len final))
 (use:forall J f H,mv G J f->derives J(next(ren f q)(rn f n)(rn f t)(rn f v)H(rn f k)(rn f final))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticGuardedSweepRemainder.selected G q n (app(var c)x)(lam A t)L len k final Z positive operator).
 intros J f m rawop out sub0 step tail0.
 pose(q1:=ren f q). pose(p1:=ren f p).
 pose(cfg1:=ltac:(lift m cfg ArithmeticFusedSymbolicSweepErasure.prepared_ren):derives J(ready p1 q1)).
 pose(fq:=and_right _ _ _ (and_right _ _ _ cfg1)).
 pose (id0:=ArithmeticSubstitutionCrossModel.unique J (q1 2)(q1 1)(rn f W)(rn f R)Zero(rn f(lam A t))(rn f(app(var c)x))rawop(rn f original)
   (and_left _ _ _ fq)ltac:(lift m mat model_rename)sub0 ltac:(lift m copied ArithmeticGuardedSubstitutionSweep.raw_ren)).
 pose proof(m _ image)as im;cbn [rename_formula] in im;rewrite !ArithmeticBinaryConstructors.binary_rename in im.
 pose (lit:=transitivity _ _ _ _ id0 im).
 pose (edge:=ArithmeticReadbackParallelNode.retarget J q1 (rn f n)rawop (app(lam(rn f A)(rn f t))(rn f x0))out lit step).
 pose proof(m _ fn)as fn1;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in fn1.
 pose (body:=contract J (rename_parameters f P)p1 q1 (rn f n)(rn f A)(rn f t)(rn f x0)(rn f l)(rn f v)(rn f lab)out
   ltac:(lift m mp conditions_rename) cfg1 fn1 ltac:(lift m arg ArithmeticLiftedPassFunctionality.seen_ren)edge).
 pose (size:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Context [rn f n;rawop;out] 2 step)).
 eapply (ArithmeticCapturedArgumentEndpoint.open_path J q1 (rn f n)out(rn f final)(rn f k)_ tail0).
 intros K g H more history;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(q2:=ren g q1).
 pose proof(more _ body)as sub1;rewrite ArithmeticParallelPassViewSyntax.contracted_rename in sub1.
 pose (res:=ArithmeticTypedSourceParallelContractum.next_intro K q2 (rn g(rn f n))(rn g(rn f t))(rn g(rn f v))H(rn g(rn f k))(rn g(rn f final))(rn g out)
   (more _ size)(ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ history)sub1 (ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ H history)).
 unfold q2,q1 in res;repeat rewrite rename_term_comp in res.
 apply (use K _ H (join _ _ _ _ _ m more)).
 unfold next,ArithmeticTypedSourceParallelContractum.next_value,sub,ren in res|-*.
 repeat rewrite rename_term_comp in res;repeat rewrite rename_term_comp;exact res.
Qed.
End ArithmeticFusedCopiedBodyHistory.
Print Assumptions ArithmeticFusedCopiedBodyHistory.contract.
Print Assumptions ArithmeticFusedCopiedBodyHistory.within.
