(** The first physical copy supplies both the body suffix and the operand
    position. Recover scope of the value actually passed at that copy inside
    the designated checker. *)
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
 ArithmeticScopeModelRecovery ArithmeticSubstitutionModelRecovery.
Module ArithmeticFusedPaidCopyEvent.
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

Definition scope_bound M v n x:=Imp(Le x(iterate 652 v))(fact(syntax_table M)(Succ(syntax_bound M))Scope[n;x]).
Lemma scope_bound_ren M v n x g:rename_formula g(scope_bound M v n x)=scope_bound(rename_parameters g M)(rn g v)(rn g n)(rn g x).
Proof. unfold scope_bound;cbn [rename_formula];rewrite iterate_rename,fact_rename;reflexivity. Qed.
Lemma with_scope G M v n x (mm:derives G(conditions M))(nn:derives G(Le n v))(bs:derives G(Le(iterate 3413 v)(syntax_bound M)))
 (visit:forall Z,(forall J g,mv G J g->sc J(rn g n)(rn g x)->derives J(rename_formula g Z))->derives G Z):
 derives G(scope_bound M v n x).
Proof.
 eapply visit;intros J g m [W[R[mr scoped]]];rewrite scope_bound_ren.
 pose(mj:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters g M))).
 apply imp_intro. eapply(ArithmeticProjectedRawInput.small _ _ _ _ _ (iterate 652(rn g v))).
 - apply under;exact(original_model _ _ mj).
 - exists W,R;split;apply under;assumption.
 - apply successor_right,under;eapply transitive;[exact(m _ nn)|apply increasing].
 - apply successor_right,here.
 - eapply transitive;[apply ArithmeticProjectedRawInput.low_cost|]. rewrite <-iterate_add.
   apply under;eapply transitive;[exact(height_monotone (153+652)3413 ltac:(lia)J(rn g v))|size_up m bs].
Qed.

Definition result M v n D y A B t F a b c i d j ca av cb bv:=
 And(rows M v(slots n D y A B F(pi a b)c i d j)t)(form M n D F a b d j ca av cb bv).
Lemma result_ren M v n D y A B t F a b c i d j ca av cb bv g:
 rename_formula g(result M v n D y A B t F a b c i d j ca av cb bv)=
 result(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g y)(rn g A)(rn g B)(rn g t)(rn g F)(rn g a)(rn g b)
 (rn g c)(rn g i)(rn g d)(rn g j)(rn g ca)(rn g av)(rn g cb)(rn g bv).
Proof.
 unfold result,form;cbn [rename_formula];rewrite ArithmeticCapturedLowerEntry.bounded_ren,
 ArithmeticSourceTypedEndpoint.typed_ren,ArithmeticRankedLookupInterfaces.grades_ren,fact_rename,ArithmeticBinaryConstructors.binary_rename.
 unfold rows,ArithmeticCapturedLowerEntry.row,ArithmeticParallelPassBounds.acted,slots;cbn [nth];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.

Theorem at_copy G X P M Z v n D A t B name x U V s fire K q r root weight xl outer original tag0 z level left m u arg x0 b0 after aftertag passed vtag
 F y fw aw len old new terminal dom cod sh count L a b c i d j ca av cb bv
 (O:=obs X)(mo:derives G(conditions O))(store:ArithmeticCapturedIntermediate.room G P M Z v)
 (cs:derives G(Le(syntax_bound O)v))(cn:derives G(Le(normal_bound O)v))
 (mk:derives G(ArithmeticOccurrenceCopyDescent.models K))(prepared:derives G(prep(pass fire)q))(fr0:derives G(fr r))
 (budget:derives G(fee q len v))(small:derives G(Le(r 0)(iterate 650 v)))(prices:derives G(fee root count v))
 (inner:derives G(src X(Succ n)(xt D(pi A B))(var name)x(pi U V)s))
 (input:derives G(data O M n D y A B t F a b c i d j ca av cb bv))(child:derives G(typed M n D y A))
 (normal:derives G(nf O n(lam A t)))
 (copy:derives G(raw(K 0)(K 1)(app(var name)x)(lam A t)original))
 (event:derives G(hit fire K Zero(lam A t)weight x xl outer original tag0 z n t level left m u arg x0 b0 after aftertag passed vtag))
 (fnrun:derives G(next q n(app(var name)x)(lam A t)fw len F))(arun:derives G(next r n x(lam A t)aw len y))
 (ad:adv G n B passed old new)(route:path G n(lam A t)(s 6)U V(s 7)old terminal dom cod sh)
 (ref0:caller G root n D dom cod(pi a b)count L a b av bv):
 derives G(result M v n D y A B t F a b c i d j ca av cb bv).
Proof.
 pose(mm:=ArithmeticCapturedIntermediate.model _ _ _ _ _ store). pose(bs:=ArithmeticCapturedIntermediate.syntax_paid _ _ _ _ _ store).
 pose(bn:=ArithmeticCapturedIntermediate.normal_paid _ _ _ _ _ store). pose(callee:=and_left _ _ _ input).
 pose(nn:=transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing [n;D;lam A t;pi A B]0 callee)cn).
 assert(pin:derives G(scope_bound M v n passed)).
 { eapply(with_scope G M v n passed mm nn bs);intros goal use.
   eapply(ArithmeticFusedCopiedFiringScope.at_copy G X fire K n D A t B name x U V s weight xl outer original tag0 z level left m u arg x0 b0 after aftertag passed vtag goal
     mo mk (and_left _ _ _ prepared)(and_left _ _ _ (and_right _ _ _ prepared))inner callee event).
   intros J g more sx _ _;exact(use J g more sx). }
 pose(ep:=and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ input)))).
 eapply(ArithmeticFusedCopiedFiringHistories.at_copy G O M fire K q r n A t name x xl weight original tag0 outer z level left m u arg x0 b0 after aftertag passed vtag F y fw aw len _
   mo mm prepared fr0 mk normal ltac:(field ep)copy event fnrun arun).
 intros J g pred word digits later clock body loc;rewrite result_ren.
 pose(qj:=ren g q). pose(rj:=ren g r). pose(Mj:=rename_parameters g M). pose(Oj:=rename_parameters g O).
 pose(now:=ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ later store).
 pose(mj:=ltac:(lift later mm conditions_rename):derives J(conditions Mj)).
 pose(oj:=ltac:(lift later mo conditions_rename):derives J(conditions Oj)).
 pose(smallj:=ltac:(size_up later small):derives J(Le(rj 0)(iterate 650(rn g v)))).
 pose(where0:=ArithmeticFusedPaidCopyBounds.position J rj (rn g n)(rn g passed)(rn g y)pred digits Zero(rn g y)(rn g v)smallj loc).
 assert(sx:sc J(rn g n)(rn g passed)).
 { exists(syntax_bound Mj),(syntax_table Mj);split;[exact(original_model _ _ mj)|].
   eapply imp_elim;[lift later pin scope_bound_ren|exact(and_left _ _ _ where0)]. }
 pose proof(later _ input)as packed;rewrite ArithmeticFusedPaidVariableSite.source_fields_ren in packed.
 pose(callee1:=and_left _ _ _ packed). pose(dec1:=and_left _ _ _ (and_right _ _ _ packed)).
 pose(formed:=and_right _ _ _ (and_right _ _ _ packed)). pose(child1:=ltac:(lift later child ArithmeticFusedCompactVariableOrigin.typed_ren):
    derives J(typed Mj (rn g n)(rn g D)(rn g y)(rn g A))).
 pose(sy:=ArithmeticFusedPaidVariableSite.scope_at_digit J Mj rj (rn g n)(rn g passed)(rn g y)pred digits Zero(rn g y)(rn g v)
   mj (ArithmeticCapturedIntermediate.syntax_paid _ _ _ _ _ now)(later _ nn)smallj loc(and_right _ _ _ child1)).
 pose(cap:=height_monotone 1264 3413 ltac:(lia)J(rn g v)).
 pose(cover:=ArithmeticFusedPaidLowerRow.scope_cost J Oj Mj (rn g v)(later _ cs)(later _ cn)
    (transitive _ _ _ _ cap(ArithmeticCapturedIntermediate.syntax_paid _ _ _ _ _ now))
    (transitive _ _ _ _ cap(ArithmeticCapturedIntermediate.normal_paid _ _ _ _ _ now))).
 pose(scope:=ArithmeticFusedMarkedCallerReturn.source_scope J Oj Mj).
 pose(bodyty:=and_left _ _ _ (and_right _ _ _ dec1)). pose(bsort:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ dec1))).
 pose(ref1:=ArithmeticFusedMarkedCallerReturn.interface_up _ _ _ _ _ _ _ _ _ _ _ _ ref0 J g later).
 pose(ad1:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ later ad).
 pose(route1:=ArithmeticFusedSymbolicClassifierHead.product_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ later route).
 rewrite ArithmeticBinaryConstructors.binary_rename in route1.
 assert(rd:derives G(ArithmeticTypedSourcePackets.read O (Succ n)(s 6)(s 7)(pi U V)))by field(and_left _ _ _ (and_right _ _ _ inner)).
 pose proof(later _ rd)as read1;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in read1.
 eapply(ArithmeticFusedPaidObservedReturn.at_histories J Oj (rename_parameters g P) Mj (rename_parameters g Z) qj rj (ren g root)(rn g v)
   (rn g n)(rn g D)(rn g y)(rn g A)(rn g t)(rn g B)(rn g F)(rn g a)(rn g b)(rn g c)(rn g i)(rn g d)(rn g j)
   (rn g passed)(rn g y)pred digits Zero word pred(lam(rn g A)(rn g t))(rn g(s 6))(rn g U)(rn g V)(rn g(s 7))
   (rn g old)(rn g new)(rn g terminal)(rn g dom)(rn g cod)(rn g sh)(rn g count)(rn g L)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g len)
   oj now ltac:(lift later (and_right _ _ _ (and_right _ _ _ prepared)) ArithmeticParallelPassObservation.frame_rename)
   ltac:(lift later fr0 ArithmeticParallelPassObservation.frame_rename)(later _ cs)(later _ cn)sx sy
   (scope _ _ _ _ oj mj cover bodyty)(scope _ _ _ _ oj mj cover bsort)(scope _ _ _ _ oj mj cover callee1)
   ltac:(lift later budget ArithmeticFusedPaidFiringRead.fields_ren)smallj ltac:(lift later prices ArithmeticFusedPaidFiringRead.fields_ren)
   callee1 dec1 child1 (and_left _ _ _ formed)(and_right _ _ _ formed)body loc read1 ad1 route1 ref1).
Qed.
End ArithmeticFusedPaidCopyEvent.
Print Assumptions ArithmeticFusedPaidCopyEvent.at_copy.
