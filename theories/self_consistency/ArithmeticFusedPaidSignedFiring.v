(** At the signed original lambda, realize the bounded row from the two
    original copy histories. The proper argument can have any shape and
    supplies its typing at its own observed classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticFusedPaidVariableSite ArithmeticFusedPaidObservedReturn ArithmeticFusedPaidCopyBounds ArithmeticFusedPaidFiringRead ArithmeticFusedPaidLowerRow
 ArithmeticFusedCopiedFiringScope ArithmeticFusedCopiedFiringHistories ArithmeticProjectedRawInput ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedMarkedCalleeHistory ArithmeticTypedSourceParallelContractum ArithmeticFusedMarkedOperandHistory ArithmeticFusedSymbolicSelectedFire
 ArithmeticFusedSymbolicSweepErasure ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicFiringProduct ArithmeticFusedSymbolicClassifierHead
 ArithmeticFusedSymbolicReadProduct ArithmeticGreedyBetaInterfaces ArithmeticOccurrenceCopyDescent ArithmeticRetainedRouteSyntax
 ArithmeticGuardedSubstitutionSweep ArithmeticCapturedIntermediate ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences
 ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry
 ArithmeticFusedCompactVariableOrigin ArithmeticNeutralTraceReadback ArithmeticSourceTypedEndpoint ArithmeticRankedLookupInterfaces
 ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram ArithmeticTypedSourcePackets ArithmeticFusedZeroHead
 ArithmeticFusedPaidCopyEvent ArithmeticFusedCopiedOperandTyping ArithmeticFusedSelectedProductFrame ArithmeticFreshProductGrades
 ArithmeticOccurrenceVariableAction ArithmeticNeutralLiteralEndpoint ArithmeticNormalizedApplicationOrigin ArithmeticSelectedStampLeaves.
Module ArithmeticFusedPaidSignedFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation lam:=(binary TLam). Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp).
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation prep:=ArithmeticFusedSymbolicSweepErasure.prepared. Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation hit:=ArithmeticFusedSymbolicSelectedFire.joined. Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation src:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation path:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation caller:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation data:=ArithmeticFusedPaidVariableSite.source_fields. Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation form:=ArithmeticFusedPaidLowerRow.formation.
Local Opaque iterate.
Local Ltac size_up m h:=let z:=fresh in pose proof(m _ h)as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z.

Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx.
Theorem at_source G X K P M Z q r qtype root v p t table fn operand fn_type os mark al bl height name x U V s arg T F Vn a b z ca av cb bv tr hs ds
 y dom cod count L fire weight xl original copied_tag outer_tag k level left m u arg0 x0 b0 after aftertag passed vtag fw aw len dword dlen actual old new terminal sh
 (O:=obs X)(n:=p 0)(D:=p 1)(A:=p 2)(B:=p 3)(sp:=slots n D y A B F(pi a b)(p 6)(p 7)(p 8)(p 9))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(mx:derives G(ArithmeticOccurrenceCopyDescent.models K))
 (idx:derives G(ArithmeticOccurrenceVariableAction.num K name Zero))
 (outer:derives G(src X n D fn operand fn_type os))
 (signed:derives G(ArithmeticFusedSelectedProductFrame.functional X table n D operand(os 0)(os 12)(os 3) A t B(p 6)(p 7)(p 8)(p 9) mark al bl height))
 (inner:derives G(src X(Succ n)(ctx p)(var name) x(pi U V)s))
 (mp:derives G(conditions P))(store:ArithmeticCapturedIntermediate.room G P M Z v)
 (cs:derives G(Le(syntax_bound O)v))(cn:derives G(Le(normal_bound O)v))
 (parent:derives G(ArithmeticNormalizedApplicationOrigin.parts P(Succ n)(ctx p)(app(var name) x)arg T U V ca av cb bv tr hs ds))
 (kids:derives G(ArithmeticNeutralLiteralEndpoint.smaller M n D F Vn a b z ca cb))
 (prepared:derives G(prep(pass fire)q))(fr0:derives G(fr r))(fc:derives G(fr qtype))
 (budget:derives G(fee q len v))(small:derives G(Le(r 0)(iterate 650 v)))
 (child:derives G(typed M n D y actual))(dom_run:derives G(next qtype n(s 0)(lam A t)dword dlen actual))
 (copy:derives G(raw(K 0)(K 1)(app(var name)x)(lam A t)original))
 (event:derives G(hit fire K Zero(lam A t)weight x xl outer_tag original copied_tag k n t level left m u arg0 x0 b0 after aftertag passed vtag))
 (fnrun:derives G(next q n(app(var name)x)(lam A t)fw len F))(arun:derives G(next r n x(lam A t)aw len y))
 (ad:adv G n B passed old new)(route:path G n(lam A t)(s 6)U V(s 7)old terminal dom cod sh)
 (prices:derives G(fee root count v))
 (ref0:caller G root n D dom cod(pi a b)count L a b av bv):
 derives G(ArithmeticFusedPaidCopyEvent.result M v n D y A B t F a b(p 6)(p 7)(p 8)(p 9)ca av cb bv).
Proof.
 pose(data0:=ArithmeticFusedPaidVariableSite.from_source G X K P M Z root v p t table fn operand fn_type os mark al bl height name x U V s arg T F Vn a b z ca av cb bv tr hs ds
    y dom cod count L ready mx idx outer signed inner mp store cs cn parent kids prices ref0).
 pose(mo:=and_left _ _ _ ready).
 pose(na:=ArithmeticFusedZeroHead.second G O ArithmeticBinaryConstructors.AppNode n fn operand mo (and_left _ _ _ (and_left _ _ _ outer))).
 assert(normal:derives G(nf O n(lam A t))).
 { eapply ArithmeticFactTransport.transport;[|exact na];repeat first[split|apply eq_reflexivity|exact tt|exact(and_left _ _ _ signed)]. }
 pose(sh0:=ArithmeticFusedCopiedOperandTyping.domain G X K n D A B name x U V s mo mx idx inner).
 pose(domain:=ArithmeticFusedZeroHead.first G O ArithmeticBinaryConstructors.LamNode n A t mo normal).
 pose(eq0:=ArithmeticFusedCopiedOperandTyping.classifier G O O qtype n A(s 0)(lam A t)actual dlen dword mo mo fc domain sh0 dom_run).
 assert(at_domain:derives G(typed M n D y A)).
 { apply and_intro;[|exact(and_right _ _ _ child)];eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ child)].
   repeat first[split|apply eq_reflexivity|exact tt|exact eq0]. }
 exact(ArithmeticFusedPaidCopyEvent.at_copy G X P M Z v n D A t B name x U V s fire K q r root weight xl outer_tag original copied_tag k level left m u arg0 x0 b0 after aftertag passed vtag
   F y fw aw len old new terminal dom cod sh count L a b (p 6)(p 7)(p 8)(p 9)ca av cb bv mo store cs cn mx prepared fr0 budget small prices
   inner data0 at_domain normal copy event fnrun arun ad route ref0).
Qed.
End ArithmeticFusedPaidSignedFiring.
Print Assumptions ArithmeticFusedPaidSignedFiring.at_source.
