(** Reconstruct both substitution/read receipts at the normal digit of a
    reducing operand. The earlier caller supplies the classifier receipt.
    The independently typed operator child supplies the returned product. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticSourceTypedEndpoint ArithmeticFusedMarkedCalleeHistory ArithmeticFusedCompactVariableOrigin ArithmeticProjectedRawInput
 ArithmeticParallelPassObservation ArithmeticFusedMarkedOperandHistory ArithmeticTypedSourceParallelContractum ArithmeticHereditaryNormalSyntax
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicReadProduct ArithmeticGreedyBetaInterfaces ArithmeticFusedCallerDigitRead
 ArithmeticFusedCopiedProductReturn ArithmeticNeutralClassifierReadback ArithmeticParallelPassBounds.
Module ArithmeticFusedCopiedHistoryReturn.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation decl:=ArithmeticFusedMarkedCalleeHistory.declaration. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation target:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation pi:=(binary TPi).
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sc_up:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation path:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation caller:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation answer:=ArithmeticFusedCopiedProductReturn.answer.
Local Abbreviation da c:=(ArithmeticGreedyBetaInterfaces.domain_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).
Local Abbreviation db c:=(ArithmeticGreedyBetaInterfaces.body_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).

Theorem at_digit G O K N q r n D t A B F a b ca i cb j x endpoint len H idx y word steps old new U body L V price terminal dom cod sh root count I av bv Z
 (s:=slots n D y A B F(pi a b)ca i cb j)
 (mo:derives G(conditions O))(mk:derives G(conditions K))(mn:derives G(conditions N))(source:derives G(decl O s t))
 (arg:derives G(typed K n D y A))(product:derives G(target N n D F(pi a b)cb))
 (fq:derives G(frame q))(fr:derives G(frame r))(sx:sc G n x)(st:sc G(Succ n)t)(sb:sc G(Succ n)B)
 (op:derives G(next q n t x word steps F))(loc:derives G(pos r n x endpoint len H idx y))
 (ad:adv G n B x old new)(route:path G n U body L V price old terminal dom cod sh)(ref0:caller G root n D dom cod(pi a b)count I a b av bv)
 (use:answer G s t a b(da ref0)av(db ref0)bv Z):derives G Z.
Proof.
 eapply (ArithmeticFusedCallerDigitRead.caller_read G r n D B x old new U body L V price terminal dom cod sh root a b count I av bv
    endpoint len H idx y Z fr sx sb loc ad route ref0).
 intros J f C cr cd c0 c1 m mc _ _ classifier.
 pose (nf:=and_left _ _ _ (and_right _ _ _ product)).
 eapply (ArithmeticFusedMarkedOperandHistory.physical J (rename_parameters f N)(ren f q)(ren f r)(rn f n)(rn f t)(rn f x)(rn f endpoint)
   (rn f len)(rn f H)(rn f idx)(rn f y)(rn f F)(rn f word)(rn f steps)_ ltac:(lift m mn conditions_rename)
   ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename) ltac:(lift m fr ArithmeticParallelPassObservation.frame_rename)
   (sc_up _ _ _ _ _ m sx)(sc_up _ _ _ _ _ m st)ltac:(lift m nf ArithmeticHereditaryNormalSyntax.normal_rename)
   ltac:(lift m op ArithmeticTypedSourceParallelContractum.next_rename)ltac:(lift m loc ArithmeticFusedMarkedOperandHistory.position_ren)).
 intros J1 g P br bd more mp subj;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun l=>g(f l)). pose (both:=join _ _ _ _ _ m more).
 pose proof(more _ classifier)as cl;rewrite ArithmeticFusedCallerDigitRead.priced_ren in cl;repeat rewrite rename_term_comp in cl.
 pose proof(both _ product)as out;rewrite ArithmeticSourceTypedEndpoint.typed_ren,ArithmeticBinaryConstructors.binary_rename in out.
 pose proof(both _ source)as dec;rewrite ArithmeticFusedMarkedCalleeHistory.declaration_ren in dec.
 repeat rewrite rename_term_comp in subj.
 eapply (ArithmeticFusedCopiedProductReturn.at_reads J1 (rename_parameters fg O)(rename_parameters fg K)P(rename_parameters g C)(rename_parameters fg N)
   (rn fg n)(rn fg D)(rn fg y)(rn fg A)(rn fg B)(rn fg F)(rn fg a)(rn fg b)(rn fg ca)(rn fg i)(rn fg cb)(rn fg j)
   (rn fg(da ref0))(rn fg av)(rn fg(db ref0))(rn fg bv)(rn fg t)br bd(rn g cr)(rn g cd)_
   ltac:(lift both mo conditions_rename)ltac:(lift both mk conditions_rename)mp ltac:(lift more mc conditions_rename)
   ltac:(lift both mn conditions_rename)dec ltac:(lift both arg ArithmeticFusedCompactVariableOrigin.typed_ren)subj cl out).
 intros J2 h M z d w e last mm result;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (use J2 (fun l=>h(fg l))M z d w e (join _ _ _ _ _ both last)mm).
 unfold ArithmeticFusedCopiedProductReturn.result,ArithmeticCapturedLowerEntry.row,ArithmeticParallelPassBounds.acted,slots,s in result|-*;cbn [nth] in result|-*.
 repeat rewrite ArithmeticBinaryConstructors.binary_rename in result;repeat rewrite rename_term_comp in result;
 repeat rewrite ArithmeticBinaryConstructors.binary_rename;exact result.
Qed.
End ArithmeticFusedCopiedHistoryReturn.
Print Assumptions ArithmeticFusedCopiedHistoryReturn.at_digit.
