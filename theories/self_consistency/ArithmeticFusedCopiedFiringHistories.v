(** Extract the operand and body receipts from the same copied contraction.
    The histories may use separate ordinary tables. Both are observed at the
    original parent clock, so its predecessor is the common residual length. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax
 ArithmeticTypedSourceParallelContractum ArithmeticFusedSymbolicSweepErasure ArithmeticGuardedSubstitutionSweep ArithmeticFusedCopiedFiringClock
 ArithmeticFusedCopiedBodyHistory ArithmeticFusedCopiedOperandPosition ArithmeticFusedMarkedOperandHistory ArithmeticLiftedPassFunctionality
 ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticOccurrenceCopyDescent ArithmeticRetainedRouteSyntax ArithmeticFusedSymbolicSelectedFire
 ArithmeticLambdaWorkerProfile ArithmeticNormalHistoryTraversal ArithmeticOrderDeductions ArithmeticDiscreteOrder.
Module ArithmeticFusedCopiedFiringHistories.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation var:=(unary TVar). Local Abbreviation prep:=ArithmeticFusedSymbolicSweepErasure.prepared. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass. Local Abbreviation hit:=ArithmeticFusedSymbolicSelectedFire.joined.
Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move.

Lemma next_ext p q n t x L k z (eq:forall i,p i=q i):next p n t x L k z=next q n t x L k z.
Proof. unfold next,ArithmeticTypedSourceParallelContractum.next_value,ArithmeticParallelPassViewSyntax.contracted,ren.
 rewrite !eq;reflexivity. Qed.
Lemma pos_ext p q n t x len L j z (eq:forall i,p i=q i):pos p n t x len L j z=pos q n t x len L j z.
Proof. unfold pos;rewrite !eq;reflexivity. Qed.

Definition answer G q r n t v F y len Z:=forall J f k L H,mv G J f->derives J(Eq(rn f len)(Succ k))->
 derives J(next(ren f q)(rn f n)(rn f t)(rn f v)L k(rn f F))->
 derives J(pos(ren f r)(rn f n)(rn f v)(rn f y)k H Zero(rn f y))->derives J(rename_formula f Z).

Lemma positive G P p q r W R n A t c x original x0 l v tag F y L H len k Z
 (mp:derives G(conditions P))(cfg:derives G(prep p q))(fr:derives G(frame r))(fn:derives G(nf P n(lam A t)))
 (mr:derives G(model W R(Succ W)))(op:derives G(raw W R(app(var c)x)(lam A t)original))(arg:derives G(raw W R x(lam A t)x0))
 (img:derives G(Eq original(app(lam A t)x0)))(step:derives G(seen p n x0 l v tag))
 (clock:derives G(Eq len(Succ k)))(fnrun:derives G(next q n(app(var c)x)(lam A t)L len F))(arun:derives G(next r n x(lam A t)H len y))
 (use:answer G q r n t v F y len Z):derives G Z.
Proof.
 pose (tail0:=ArithmeticFusedCopiedOperandPosition.after_copy G p r W R n x(lam A t)x0 l v tag y H len k fr
   (and_left _ _ _ cfg)(and_left _ _ _ (and_right _ _ _ cfg))mr arg step clock arun).
 eapply (ArithmeticFusedCopiedBodyHistory.within G P p q W R n A t c x x0 l v tag original F L len k Z mp cfg fn mr op img step clock fnrun).
 intros J f word m body.
 eapply (ArithmeticFusedCopiedOperandPosition.endpoint J (ren f r)(rn f n)(rn f v)(rn f y)(rn f k)_ ltac:(lift m tail0 ArithmeticLambdaWorkerProfile.prefix_rename)).
 intros K g digits more loc;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(more _ body)as h0;rewrite ArithmeticTypedSourceParallelContractum.next_rename,!rename_term_comp in h0.
 rewrite (next_ext _ (ren (fun i=>g(f i))q) _ _ _ _ _ _ (fun i=>rename_term_comp (q i) g f)) in h0.
 rewrite (pos_ext _ (ren (fun i=>g(f i))r) _ _ _ _ _ _ _ (fun i=>rename_term_comp (r i) g f)) in loc.
 repeat rewrite rename_term_comp in loc.
 pose (both:=join _ _ _ _ _ m more).
 exact (use K _ (rn (fun i=>g(f i)) k)(rn g word)digits both (both _ clock) h0 loc).
Qed.

Lemma at_predecessor G P p K q r n A t c x xl weight original tag0 outer z level left m u a x0 b0 after aftertag v vtag F y L H len Z
 (mp:derives G(conditions P))(cfg:derives G(prep(pass p)q))(fr:derives G(frame r))
 (mk:derives G(ArithmeticOccurrenceCopyDescent.models K))(fn:derives G(nf P n(lam A t)))(k0:derives G(BEx len(Eq(shift_term len)(Succ(Var 0)))))
 (copied:derives G(raw(K 0)(K 1)(app(var c)x)(lam A t)original))
 (event:derives G(hit p K Zero(lam A t)weight x xl outer original tag0 z n t level left m u a x0 b0 after aftertag v vtag))
 (fnrun:derives G(next q n(app(var c)x)(lam A t)L len F))(arun:derives G(next r n x(lam A t)H len y))
 (use:answer G q r n t v F y len Z):derives G Z.
Proof.
 pose (mr:=and_left _ _ _ mk). pose (im:=and_left _ _ _ event). pose (img:=and_left _ _ _ im).
 pose (arg:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ im))).
 pose (edge:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ event))).
 eapply ex_elim;[exact k0|];unfold shift_formula.
 match goal with |-derives (?E::?D) _=>pose(J:=E::D);pose(mv0:=ArithmeticSourceModelWitnesses.under_binder G E);pose(clock:=and_right _ _ _ (here D E)) end.
 pose proof(mv0 _ fnrun)as run1;rewrite ArithmeticTypedSourceParallelContractum.next_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in run1.
 pose proof(mv0 _ arun)as run2;rewrite ArithmeticTypedSourceParallelContractum.next_rename,ArithmeticBinaryConstructors.binary_rename in run2.
 pose proof(mv0 _ copied)as op;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in op.
 pose proof(mv0 _ arg)as arg1;change (derives J(rename_formula S(raw(K 0)(K 1)x(lam A t)x0))) in arg1;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren,ArithmeticBinaryConstructors.binary_rename in arg1.
 pose proof(mv0 _ img)as img1;cbn [rename_formula] in img1;rewrite !ArithmeticBinaryConstructors.binary_rename in img1.
 pose proof(mv0 _ fn)as fn1;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in fn1.
 eapply (positive J(rename_parameters S P)(ren S(pass p))(ren S q)(ren S r)(rn S(K 0))(rn S(K 1))(rn S n)(rn S A)(rn S t)(rn S c)(rn S x)
   (rn S original)(rn S x0)(rn S b0)(rn S v)(rn S vtag)(rn S F)(rn S y)(rn S L)(rn S H)(rn S len)(Var 0)_ ltac:(lift mv0 mp conditions_rename)
   ltac:(lift mv0 cfg ArithmeticFusedSymbolicSweepErasure.prepared_ren) ltac:(lift mv0 fr ArithmeticParallelPassObservation.frame_rename) fn1
   ltac:(lift mv0 mr model_rename)op arg1 img1 ltac:(lift mv0 edge ArithmeticLiftedPassFunctionality.seen_ren)clock run1 run2).
 intros B f k word digits more eq0 body loc;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite (next_ext _ (ren(fun j=>f(S j))q) _ _ _ _ _ _ (fun i=>rename_term_comp (q i) f S)) in body.
 rewrite (pos_ext _ (ren(fun j=>f(S j))r) _ _ _ _ _ _ _ (fun i=>rename_term_comp (r i) f S)) in loc.
 repeat rewrite rename_term_comp in body;repeat rewrite rename_term_comp in loc;rewrite rename_term_comp in eq0.
 exact (use B _ k word digits (join _ _ _ _ _ mv0 more)eq0 body loc).
Qed.
Theorem at_copy G P Q p K q r n A t c x xl weight original tag0 outer z level left m u a x0 b0 after aftertag v vtag F y L H len Z
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(cfg:derives G(prep(pass p)q))(fr:derives G(frame r))
 (mk:derives G(ArithmeticOccurrenceCopyDescent.models K))(fn:derives G(nf P n(lam A t)))(ep:derives G(nf Q n F))
 (copied:derives G(raw(K 0)(K 1)(app(var c)x)(lam A t)original))
 (event:derives G(hit p K Zero(lam A t)weight x xl outer original tag0 z n t level left m u a x0 b0 after aftertag v vtag))
 (fnrun:derives G(next q n(app(var c)x)(lam A t)L len F))(arun:derives G(next r n x(lam A t)H len y))
 (use:answer G q r n t v F y len Z):derives G Z.
Proof.
 pose (clock:=ArithmeticFusedCopiedFiringClock.predecessor G Q q n(app(var c)x)(lam A t)L len F(K 0)(K 1)original A t x0 mq
   (and_right _ _ _ (and_right _ _ _ cfg))(and_left _ _ _ mk)copied(and_left _ _ _ (and_left _ _ _ event))fnrun ep).
 exact (at_predecessor G P p K q r n A t c x xl weight original tag0 outer z level left m u a x0 b0 after aftertag v vtag F y L H len Z
    mp cfg fr mk fn clock copied event fnrun arun use).
Qed.

Theorem at_paid_clock G P p K q r n A t c x xl weight original tag0 outer z level left m u a x0 b0 after aftertag v vtag F y L H len Z
 (mp:derives G(conditions P))(cfg:derives G(prep(pass p)q))(fr:derives G(frame r))
 (mk:derives G(ArithmeticOccurrenceCopyDescent.models K))(fn:derives G(nf P n(lam A t)))(paid:derives G(Le(Succ Zero)len))
 (copied:derives G(raw(K 0)(K 1)(app(var c)x)(lam A t)original))
 (event:derives G(hit p K Zero(lam A t)weight x xl outer original tag0 z n t level left m u a x0 b0 after aftertag v vtag))
 (fnrun:derives G(next q n(app(var c)x)(lam A t)L len F))(arun:derives G(next r n x(lam A t)H len y))
 (use:answer G q r n t v F y len Z):derives G Z.
Proof.
 unshelve eapply (at_predecessor G P p K q r n A t c x xl weight original tag0 outer z level left m u a x0 b0 after aftertag v vtag F y L H len Z
    mp cfg fr mk fn _ copied event fnrun arun use).
 eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G len)| |apply here].
 apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply ArithmeticOrderDeductions.right_equality;[apply here|apply under;exact paid].
Qed.
End ArithmeticFusedCopiedFiringHistories.
Print Assumptions ArithmeticFusedCopiedFiringHistories.at_copy.
Print Assumptions ArithmeticFusedCopiedFiringHistories.at_paid_clock.
