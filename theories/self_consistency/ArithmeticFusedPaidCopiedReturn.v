(** Combine both physical reads in the same bounded lower row at a copied
    variable-headed application. The caller's original signed ReadN prices
    the classifier. The callee's own physical suffix prices the subject. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticProjectedRawInput
 ArithmeticFusedCalleeReceipt ArithmeticFusedMarkedOperandHistory ArithmeticFusedPaidFiringRead ArithmeticFusedPaidCallerRead ArithmeticFusedPaidLowerRow ArithmeticFusedSymbolicFiringProduct
 ArithmeticFusedSymbolicReadProduct ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicReadPath ArithmeticFusedSymbolicPlateauSweep
 ArithmeticNeutralTraceReadback ArithmeticNeutralClassifierReadback ArithmeticBinaryConstructors ArithmeticTypedSourcePackets ArithmeticNormalHistorySyntax
 ArithmeticFusedMarkedCalleeHistory ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry
 ArithmeticNormalizedProgram ArithmeticAuxiliaryTypingConstructors ArithmeticRankedLookupInterfaces ArithmeticTypedEnvironmentSyntax ArithmeticFusedMarkedCallerReturn ArithmeticNormalizedApplicationOrigin
 ArithmeticCapturedDependentApplication ArithmeticTypedSourceTransfer ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness
 ArithmeticGreedyBetaInterfaces ArithmeticGreedyProductGrades ArithmeticFusedHigherProductInterface ArithmeticFusedHigherComponentScripts ArithmeticNeutralLiteralEndpoint.
Module ArithmeticFusedPaidCopiedReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation sc_up:=ArithmeticProjectedRawInput.scoped_up. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation pair P:=(ArithmeticNeutralClassifierReadback.receipt
 (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation path:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation caller:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation bounded_rows:=ArithmeticCapturedLowerEntry.bounded_rows.
Local Abbreviation formation:=ArithmeticFusedPaidLowerRow.formation. Local Abbreviation dec:=ArithmeticFusedMarkedCalleeHistory.declaration.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation target:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Opaque iterate.
Local Ltac size_up m h:=let z:=fresh in pose proof(m _ h)as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z.

Lemma priced_classifier_at_cut G O M r root v n k B x old new endpoint H len idx y z operand t T script terminal rounds word W R
 (mo:derives G(conditions O))(mm:derives G(conditions M))(fr0:derives G(fr r))
 (fee0:derives G(fee root rounds v))(bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (cs:derives G(Le(syntax_bound O)v))(cn:derives G(Le(normal_bound O)v))(uo:derives G(Le operand v))(nb:derives G(Le n v))
 (bb0:derives G(Le B v))(yy:derives G(Le y(iterate 650 v)))(zz:derives G(Le z (iterate 301 v)))
 (so:sc G n operand)(sx:sc G n x)(sy:sc G n y)(sB:sc G(Succ n)B)
 (cut:derives G(Le k n))(head:derives G(read O(Succ n)t script T))(nz:derives G(nf M n z ))
 (ad:adv G n B x old new)(loc:derives G(pos r n x endpoint len H idx y))
 (mr:derives G(model W R(Succ W)))(sub1:derives G(fact R(Succ W)Substitute[k;operand;t;old]))
 (sub2:derives G(fact R(Succ W)Substitute[k;operand;T;terminal]))
 (frame0:derives G(fr root))(walk:derives G(hist(root 0)(root 5)n terminal z rounds word)):
 derives G(ArithmeticFusedCalleeReceipt.priced M(iterate 1100 v)n y B z).
Proof.
 pose(sm:=height_monotone 1100 1264 ltac:(lia)G v).
 eapply (ArithmeticFusedPaidCallerRead.at_cut G O M M root v n k operand t T script old terminal z rounds word W R _
   mo mm mm frame0 cs cn uo cut so
   (ArithmeticFusedSymbolicClassifierAdvance.before_scope _ _ _ _ _ _ ad)fee0 zz (transitive _ _ _ _ sm bs)(transitive _ _ _ _ sm bn)
   head mr sub1 sub2 walk nz).
 intros J f d m price rd;rewrite ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename.
 rewrite iterate_rename in price.
 pose(ad1:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m ad). pose(M1:=rename_parameters f M).
 eapply (ArithmeticFusedPaidCallerRead.at_digit J M1 M1(ren f r)(rn f v)(rn f n)(rn f B)(rn f x)(rn f old)(rn f new)
   (rn f endpoint)(rn f H)(rn f len)(rn f idx)(rn f y)(rn f z)d _
   ltac:(lift m mm conditions_rename)ltac:(lift m mm conditions_rename)ltac:(lift m fr0 ArithmeticParallelPassObservation.frame_rename)
   (sc_up _ _ _ _ _ m sx)(sc_up _ _ _ _ _ m sB)(sc_up _ _ _ _ _ m sy)(m _ nb)(m _ bb0)ltac:(size_up m yy)
   ltac:(size_up m zz)
   ltac:(size_up m bs)ltac:(size_up m bn)ad1 ltac:(lift m loc ArithmeticFusedMarkedOperandHistory.position_ren)rd price).
 eapply ArithmeticFusedCalleeReceipt.physical;[lift m mm conditions_rename|exact(sc_up _ _ _ _ _ m sy)|exact(sc_up _ _ _ _ _ m sB)|
 exact(m _ nb)|size_up m yy|exact(m _ bb0)|size_up m bs].
Qed.

Lemma classifier_at_cut G O M r root v n k B x old new endpoint H len idx y z operand t T script terminal rounds word W R
 (mo:derives G(conditions O))(mm:derives G(conditions M))(fr0:derives G(fr r))
 (fee0:derives G(fee root rounds v))(bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (cs:derives G(Le(syntax_bound O)v))(cn:derives G(Le(normal_bound O)v))(uo:derives G(Le operand v))(nb:derives G(Le n v))
 (bb0:derives G(Le B v))(yy:derives G(Le y(iterate 650 v)))(zz:derives G(Le z (iterate 301 v)))
 (so:sc G n operand)(sx:sc G n x)(sy:sc G n y)(sB:sc G(Succ n)B)
 (cut:derives G(Le k n))(head:derives G(read O(Succ n)t script T))(nz:derives G(nf M n z ))
 (ad:adv G n B x old new)(loc:derives G(pos r n x endpoint len H idx y))
 (mr:derives G(model W R(Succ W)))(sub1:derives G(fact R(Succ W)Substitute[k;operand;t;old]))
 (sub2:derives G(fact R(Succ W)Substitute[k;operand;T;terminal]))
 (frame0:derives G(fr root))(walk:derives G(hist(root 0)(root 5)n terminal z rounds word)):
 derives G(pair M n y B z ).
Proof.
 eapply ArithmeticFusedCalleeReceipt.forget.
 exact(priced_classifier_at_cut G O M r root v n k B x old new endpoint H len idx y z operand t T script terminal rounds word W R
 mo mm fr0 fee0 bs bn cs cn uo nb bb0 yy zz so sx sy sB cut head nz ad loc mr sub1 sub2 frame0 walk).
Qed.

Lemma classifier G O M r root v n B x old new endpoint H len idx y aa bb operand t U V script terminal dom cod sh rounds word D av bv
 (mo:derives G(conditions O))(mm:derives G(conditions M))(fr0:derives G(fr r))
 (fee0:derives G(fee root rounds v))(bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (cs:derives G(Le(syntax_bound O)v))(cn:derives G(Le(normal_bound O)v))(uo:derives G(Le operand v))(nb:derives G(Le n v))
 (bb0:derives G(Le B v))(yy:derives G(Le y(iterate 650 v)))(zz:derives G(Le(pi aa bb)(iterate 301 v)))
 (so:sc G n operand)(sx:sc G n x)(sy:sc G n y)(sB:sc G(Succ n)B)
 (head:derives G(read O(Succ n)t script(pi U V)))(nz:derives G(nf M n(pi aa bb)))
 (ad:adv G n B x old new)(loc:derives G(pos r n x endpoint len H idx y))
 (route:path G n operand t U V script old terminal dom cod sh)(ref0:caller G root n D dom cod(pi aa bb)rounds word aa bb av bv):
 derives G(pair M n y B(pi aa bb)).
Proof.
 destruct route as [[W R mr sub1 sub2 V1 V2 V3 V4 T1 T2 T3 T4 chart k cost red] eqterm shift0 first second].
 pose(walk:=ArithmeticFusedSymbolicPlateauSweep.rename_history G root n(pi dom cod)terminal(pi aa bb)(pi aa bb)rounds word
    (symmetry _ _ _ eqterm)(eq_reflexivity _ _)(ArithmeticGreedyBetaInterfaces.product_path _ _ _ _ _ _ _ _ _ _ _ _ _ ref0)).
 exact(classifier_at_cut G O M r root v n Zero B x old new endpoint H len idx y (pi aa bb) operand t(pi U V)script terminal rounds word W R
   mo mm fr0 fee0 bs bn cs cn uo nb bb0 yy zz so sx sy sB (zero G n)head nz ad loc mr sub1 sub2
   (ArithmeticGreedyBetaInterfaces.observer _ _ _ _ _ _ _ _ _ _ _ _ _ ref0)walk).
Qed.

Theorem at_cut_histories G O M q r root v packed n k D y A t B F a b ca i cb j x endpoint len H idx word steps original_operand cod_term cod_type
 cost old new terminal W R rounds L caller_a av caller_b bv
 (s:=slots n D y A B F(pi a b)ca i cb j)
 (mo:derives G(conditions O))(mm:derives G(conditions M))(fq:derives G(fr q))(fr0:derives G(fr r))
 (cs:derives G(Le(syntax_bound O)v))(cn:derives G(Le(normal_bound O)v))
 (bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (size:derives G(Le(Add(syntax_bound M)(normal_bound M))(iterate 3671 packed)))
 (sx:sc G n x)(sy:sc G n y)(st:sc G(Succ n)t)(sB:sc G(Succ n)B)(so:sc G n original_operand)
 (xx:derives G(Le x v))(yy:derives G(Le y(iterate 650 v)))(ff:derives G(Le F(iterate 301 v)))
 (zz:derives G(Le(pi a b)(iterate 301 v)))(fee1:derives G(fee q steps v))(fee2:derives G(fee root rounds v))
 (nb:derives G(Le n v))(tt0:derives G(Le t v))(bb0:derives G(Le B v))(uo:derives G(Le original_operand v))
 (prod:derives G(nf M n(pi A B)))(decl:derives G(dec M s t))
 (operand:derives G(typed M n D y A))(product:derives G(target M n D F(pi a b)cb))(ranks:derives G(grades M n D a b caller_a av caller_b bv))
 (run:derives G(next q n t x word steps F))(loc:derives G(pos r n x endpoint len H idx y))
 (cut:derives G(Le k n))(head:derives G(read O(Succ n)cod_term cost cod_type))(ad:adv G n B x old new)
 (mr:derives G(model W R(Succ W)))(before:derives G(fact R(Succ W)Substitute[k;original_operand;cod_term;old]))
 (after:derives G(fact R(Succ W)Substitute[k;original_operand;cod_type;terminal]))
 (frame0:derives G(fr root))(walk:derives G(hist(root 0)(root 5)n terminal(pi a b)rounds L)):
 derives G(And(bounded_rows M packed s t)(formation M n D F a b cb j caller_a av caller_b bv)).
Proof.
 eapply (ArithmeticFusedPaidLowerRow.in_checker G M packed n D y A t B F ca i cb j a b caller_a av caller_b bv
   mm size prod decl operand product ranks).
 - eapply (ArithmeticFusedPaidFiringRead.at_digit G M M q r v n t x F word steps endpoint H len idx y _
     mm mm fq fr0 sx st sy nb xx tt0 yy ff fee1 ltac:(field product)bs bn run loc).
   apply ArithmeticFusedPaidLowerRow.close.
 - exact (classifier_at_cut G O M r root v n k B x old new endpoint H len idx y (pi a b) original_operand cod_term cod_type
   cost terminal rounds L W R mo mm fr0 fee2 bs bn cs cn uo nb bb0 yy zz so sx sy sB cut head ltac:(field product)
   ad loc mr before after frame0 walk).
Qed.

Theorem at_histories G O M q r root v packed n D y A t B F a b ca i cb j x endpoint len H idx word steps original_operand cod_term U V
 cost old new terminal dom cod sh rounds L caller_a av caller_b bv
 (s:=slots n D y A B F(pi a b)ca i cb j)
 (mo:derives G(conditions O))(mm:derives G(conditions M))(fq:derives G(fr q))(fr0:derives G(fr r))
 (cs:derives G(Le(syntax_bound O)v))(cn:derives G(Le(normal_bound O)v))
 (bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (size:derives G(Le(Add(syntax_bound M)(normal_bound M))(iterate 3671 packed)))
 (sx:sc G n x)(sy:sc G n y)(st:sc G(Succ n)t)(sB:sc G(Succ n)B)(so:sc G n original_operand)
 (xx:derives G(Le x v))(yy:derives G(Le y(iterate 650 v)))(ff:derives G(Le F(iterate 301 v)))
 (zz:derives G(Le(pi a b)(iterate 301 v)))(fee1:derives G(fee q steps v))(fee2:derives G(fee root rounds v))
 (callee:derives G(ty O n D original_operand(pi A B)))(decl:derives G(dec O s t))
 (operand:derives G(typed M n D y A))(product:derives G(target M n D F(pi a b)cb))(ranks:derives G(grades M n D a b caller_a av caller_b bv))
 (run:derives G(next q n t x word steps F))(loc:derives G(pos r n x endpoint len H idx y))
 (head:derives G(read O(Succ n)cod_term cost(pi U V)))(ad:adv G n B x old new)
 (route:path G n original_operand cod_term U V cost old terminal dom cod sh)(ref0:caller G root n D dom cod(pi a b)rounds L a b av bv):
 derives G(And(bounded_rows M packed s t)(formation M n D F a b cb j caller_a av caller_b bv)).
Proof.
 pose(space:=ArithmeticFusedPaidLowerRow.scope_cost G O M v cs cn bs bn).
 pose(b0:=fun k=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing
   [n;D;original_operand;pi A B] k callee)cn).
 pose(b1:=fun k=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing
   [Succ n;binary GExtend D A;t;B]k(and_left _ _ _ (and_right _ _ _ decl)))cn).
 eapply (ArithmeticFusedPaidLowerRow.bounded G O M packed n D y A t B F original_operand ca i cb j a b caller_a av caller_b bv
   mo mm space size callee decl operand product ranks).
 - eapply (ArithmeticFusedPaidFiringRead.at_digit G M M q r v n t x F word steps endpoint H len idx y _
     mm mm fq fr0 sx st sy(b0 0)xx(b1 2)yy ff fee1 ltac:(field product)bs bn run loc).
   apply ArithmeticFusedPaidLowerRow.close.
 - exact (classifier G O M r root v n B x old new endpoint H len idx y a b original_operand cod_term U V cost terminal dom cod sh rounds L D av bv
     mo mm fr0 fee2 bs bn cs cn(b0 2)(b0 0)(b1 3)yy zz so sx sy sB head ltac:(field product)ad loc route ref0).
Qed.
End ArithmeticFusedPaidCopiedReturn.
Print Assumptions ArithmeticFusedPaidCopiedReturn.classifier.
Print Assumptions ArithmeticFusedPaidCopiedReturn.at_histories.
Print Assumptions ArithmeticFusedPaidCopiedReturn.at_cut_histories.
Print Assumptions ArithmeticFusedPaidCopiedReturn.priced_classifier_at_cut.
