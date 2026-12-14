(** Recover a returned product at a copied variable-headed operator. The
    input typings concern the original lambda and the normalized proper
    children of two consecutive original applications. All physical reads
    and the sort of the returned product are reconstructed inside EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDomainSyntax ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticFusedCopiedFiringHistories ArithmeticFusedCopiedHistoryReturn ArithmeticFusedCopiedProductReturn ArithmeticFusedMarkedZeroGrades ArithmeticFusedSelectedProductFrame ArithmeticFusedZeroHead ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticCallCongruence ArithmeticFusedCopiedOperandTyping
 ArithmeticFusedCallerProductTyping ArithmeticFusedMarkedCalleeHistory ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticRankedLookupInterfaces ArithmeticFreshProductGrades
 ArithmeticLambdaCallOrigin ArithmeticLambdaGradeDecoration ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOccurrenceVariableAction
 ArithmeticOccurrenceCopyDescent ArithmeticOriginalApplicationOccurrences ArithmeticNeutralLiteralEndpoint ArithmeticNormalizedApplicationOrigin
 ArithmeticTermTowerBounds ArithmeticTypedSourceTransfer ArithmeticSourceTypedEndpoint ArithmeticFusedCompactVariableOrigin ArithmeticProjectedRawInput
 ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticFusedSymbolicSelectedFire ArithmeticRetainedRouteSyntax
 ArithmeticFusedSymbolicSweepErasure ArithmeticParallelPassBounds ArithmeticGuardedSubstitutionSweep ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicReadProduct
 ArithmeticGreedyBetaInterfaces ArithmeticFusedMarkedCallerReturn ArithmeticFusedSymbolicFiringProduct ArithmeticFusedSymbolicClassifierHead.
Module ArithmeticFusedCopiedPhysicalReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation lam:=(binary TLam). Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sc_up:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation hit:=ArithmeticFusedSymbolicSelectedFire.joined. Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation prep:=ArithmeticFusedSymbolicSweepErasure.prepared.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation path:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation caller:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation answer:=ArithmeticFusedCopiedProductReturn.answer.
Local Abbreviation da c:=(ArithmeticGreedyBetaInterfaces.domain_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).
Local Abbreviation db c:=(ArithmeticGreedyBetaInterfaces.body_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).
Local Abbreviation tier:=ArithmeticTermTowerBounds.iterate. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.

Theorem at_source G X K P Q M O p f q r qtype bound t table original_fn original_arg original_type orig_slots mark al bl height name x U V s arg T F Vn a b z lcode av rcode bv tr hs ds
 xl weight original tag0 outer k level left m u a0 x0 b0 after aftertag v vtag y L H len domword domlen actual
 old new terminal dom cod sh root count I Z
 (n:=p 0)(D:=p 1)(A:=p 2)(B:=p 3)(sp:=slots n D y A B F(pi a b)(p 6)(p 7)(p 8)(p 9))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))
 (original_call:derives G(ArithmeticOriginalApplicationOccurrences.origin X n D original_fn original_arg original_type orig_slots))
 (signed:derives G(ArithmeticFusedSelectedProductFrame.functional X table n D original_arg (orig_slots 0)(orig_slots 12)(orig_slots 3)
   A t B (p 6)(p 7)(p 8)(p 9)mark al bl height))
 (mk:derives G(ArithmeticOccurrenceCopyDescent.models K))(idx:derives G(ArithmeticOccurrenceVariableAction.num K name Zero))
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(mm:derives G(conditions M))(mo:derives G(conditions O))
 (ix:derives G(inc(obs X)M))(ip:derives G(inc P M))(iq:derives G(inc Q M))
 (sb:derives G(Le(tier 256 bound)(syntax_bound M)))(nb:derives G(Le(tier 256 bound)(normal_bound M)))
 (qc:derives G(Le(normal_bound Q)bound))(xc:derives G(Le(syntax_bound(obs X))bound))
 (inner:derives G(ArithmeticOriginalApplicationOccurrences.origin X(Succ n)(ctx p)(var name)x(pi U V)s))
 (parent:derives G(ArithmeticNormalizedApplicationOrigin.parts P(Succ n)(ctx p)(app(var name)x)arg T U V lcode av rcode bv tr hs ds))
 (kids:derives G(ArithmeticNeutralLiteralEndpoint.smaller Q n D F Vn a b z lcode rcode))
 (child:derives G(typed O n D y actual))(domframe:derives G(frame qtype))(domrun:derives G(next qtype n(s 0)(lam A t)domword domlen actual))
 (cfg:derives G(prep(pass f)q))(fr:derives G(frame r))
 (copy:derives G(raw(K 0)(K 1)(app(var name)x)(lam A t)original))
 (event:derives G(hit f K Zero(lam A t)weight x xl outer original tag0 k n t level left m u a0 x0 b0 after aftertag v vtag))
 (fnrun:derives G(next q n(app(var name)x)(lam A t)L len F))(arun:derives G(next r n x(lam A t)H len y))
 (sv:sc G n v)(st:sc G(Succ n)t)(sB:sc G(Succ n)B)
 (ad:adv G n B v old new)(route:path G n(lam A t)(s 6)U V(s 7)old terminal dom cod sh)
 (ref0:caller G root n D dom cod(pi a b)count I a b av bv)
 (use:answer G sp t a b(da ref0)av(db ref0)bv Z):derives G Z.
Proof.
 pose(mx:=and_left _ _ _ ready).
 pose(head:=and_left _ _ _ original_call).
 pose(sorts:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ head)))).
 pose(cost:=ArithmeticFusedMarkedZeroGrades.at_mark G X table K n D original_arg(orig_slots 0)(orig_slots 12)(orig_slots 2)(orig_slots 3)
   A t B(p 6)(p 7)(p 8)(p 9)mark al bl height name x U V s mx mk idx signed ltac:(field head)(and_left _ _ _ sorts)inner).
 pose(fixed:=ArithmeticFusedCallerProductTyping.at_children G X P Q M bound(Succ n)(ctx p)n D(var name)x arg U V T F Vn a b z
    lcode av rcode bv tr hs ds s mx mp mm ix ip iq sb nb qc xc inner parent kids).
 assert(ep:derives G(ArithmeticSourceTypedEndpoint.typed M n D F(pi a b)(p 8))).
 { apply and_intro;[field fixed|apply and_intro;[field fixed|apply and_intro;[|field fixed]]].
   eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ fixed)))].
   repeat first[split|apply eq_reflexivity|exact tt|unfold unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact(and_right _ _ _ cost)]]. }
 assert(src:derives G(ArithmeticFusedMarkedCalleeHistory.declaration (obs X) sp t)).
 { apply and_intro;[field signed|apply and_intro;field signed]. }
 pose(old_normal:=ArithmeticFusedZeroHead.second G (obs X) ArithmeticBinaryConstructors.AppNode n original_fn original_arg mx (and_left _ _ _ head)).
 assert(normal:derives G(nf(obs X)n(lam A t))).
 { eapply ArithmeticFactTransport.transport;[|exact old_normal];repeat first[split|apply eq_reflexivity|exact tt|exact(and_left _ _ _ signed)]. }
 pose (shift:=ArithmeticFusedCopiedOperandTyping.domain G X K n D A B name x U V s mx mk idx inner).
 pose (domain_normal:=ArithmeticFusedZeroHead.first G (obs X) ArithmeticBinaryConstructors.LamNode n A t mx normal).
 pose(eq0:=ArithmeticFusedCopiedOperandTyping.classifier G(obs X)(obs X)qtype n A(s 0)(lam A t)actual domlen domword mx mx domframe domain_normal shift domrun).
 assert(operand:derives G(typed O n D y A)).
 { apply and_intro;[|field child];eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ child)].
   exact (eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq0,tt)))). }
 eapply (ArithmeticFusedCopiedFiringHistories.at_copy G(obs X)Q f K q r n A t name x xl weight original tag0 outer k level left m u a0 x0 b0 after aftertag v vtag F y L H len Z
   mx mq cfg fr mk normal ltac:(field (and_left _ _ _ kids)) copy event fnrun arun).
 intros J g pred word digits more clock body loc.
 pose proof(more _ ep)as ep1;rewrite ArithmeticSourceTypedEndpoint.typed_ren,ArithmeticBinaryConstructors.binary_rename in ep1.
 pose proof(more _ src)as src1;rewrite ArithmeticFusedMarkedCalleeHistory.declaration_ren in src1.
 pose (ad1:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ more ad).
 pose (route1:=ArithmeticFusedSymbolicClassifierHead.product_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ more route).
 pose (ref1:=ArithmeticFusedMarkedCallerReturn.interface_up _ _ _ _ _ _ _ _ _ _ _ _ ref0 J g more).
 eapply (ArithmeticFusedCopiedHistoryReturn.at_digit J(rename_parameters g(obs X))(rename_parameters g O)(rename_parameters g M)(ren g q)(ren g r)
   (rn g n)(rn g D)(rn g t)(rn g A)(rn g B)(rn g F)(rn g a)(rn g b)(rn g(p 6))(rn g(p 7))(rn g(p 8))(rn g(p 9))(rn g v)(rn g y)
   pred digits Zero(rn g y)word pred(rn g old)(rn g new)(rn g(lam A t))(rn g(s 6))(rn g U)(rn g V)(rn g(s 7))(rn g terminal)
   (rn g dom)(rn g cod)(rn g sh)(ren g root)(rn g count)(rn g I)(rn g av)(rn g bv)_ ltac:(lift more mx conditions_rename)
   ltac:(lift more mo conditions_rename) ltac:(lift more mm conditions_rename)src1 ltac:(lift more operand ArithmeticFusedCompactVariableOrigin.typed_ren)ep1
   ltac:(lift more (and_right _ _ _ (and_right _ _ _ cfg)) ArithmeticParallelPassObservation.frame_rename)
   ltac:(lift more fr ArithmeticParallelPassObservation.frame_rename)(sc_up _ _ _ _ _ more sv)(sc_up _ _ _ _ _ more st)(sc_up _ _ _ _ _ more sB)
   body loc ad1 route1 ref1).
 intros J1 h N z1 d1 z2 d2 last cfg1 packet;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (use J1 _ N z1 d1 z2 d2 (join _ _ _ _ _ more last)cfg1).
 unfold ref1 in packet;destruct ref0;cbn [ArithmeticFusedMarkedCallerReturn.interface_up ArithmeticGreedyBetaInterfaces.domain_sort ArithmeticGreedyBetaInterfaces.body_sort] in packet|-*.
 unfold ArithmeticFusedCopiedProductReturn.result,ArithmeticCapturedLowerEntry.row,ArithmeticParallelPassBounds.acted,slots,sp in packet|-*;cbn [nth] in packet|-*.
 repeat rewrite ArithmeticBinaryConstructors.binary_rename in packet;repeat rewrite rename_term_comp in packet;repeat rewrite ArithmeticBinaryConstructors.binary_rename;exact packet.
Qed.
End ArithmeticFusedCopiedPhysicalReturn.
Print Assumptions ArithmeticFusedCopiedPhysicalReturn.at_source.
