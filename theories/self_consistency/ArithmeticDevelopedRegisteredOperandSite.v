(** Read the returned lambda of a selected-variable beta from the registered
    caller and the offset path of its original right child. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticDevelopedRegisteredOperandCopy
 ArithmeticDevelopedSourcePolicy ArithmeticFusedSelectedIndexedPosition ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedFiringAfterOffsets
 ArithmeticDevelopedRootOperand ArithmeticFusedSelectedPathStart ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix
 ArithmeticFusedOccurrenceCopyTree ArithmeticSelectedStampWitness ArithmeticFusedSelectedApplication ArithmeticSelectedStampStorage
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandStamp ArithmeticTypingRowDescent
 ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSelectedTypedMark ArithmeticFusedOccurrenceCopyPolicy
 ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticHereditaryNormalSetup ArithmeticUniformContractumSupply
 ArithmeticFusedOccurrenceCopyHead ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticTypedEnvironmentSyntax
 ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer ArithmeticRankedLookupInterfaces ArithmeticFusedOccurrenceCopyInterface ArithmeticUniformRankedNodes.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCopiedOperandPrices ArithmeticDevelopedSelectedOperandIdentity
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedSymbolicRecursiveTyping ArithmeticOrderDeductions.
Module ArithmeticDevelopedRegisteredOperandSite.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectGet.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Theorem at_source G X Z P0 w U0 U1 D0 V0 T0 oh th fn x o addr p s r d old F R P
 K F0 ST SR budget v ctrl tick k D u C cod ca0 av cb0 bv tr hc ha ann body raw0 script L H Y ca i cb j
 K0 z A B returned V ac ai bc bi xx hh yy ss copy label0 flag lamA lamB
 (E:=addr 1)(Q:=obs X)(M:=ArithmeticFusedSymbolicOffsetRoot.target F0 ST SR)
 (authorization:derives G(grant X Z P0 w U0 U1 D0 V0 T0 oh th))
 (resources:ArithmeticFusedPathDeclarationProductRanks.resources G Q K M F0 ST SR budget v ctrl)
 (stamp:derives G(ArithmeticFusedOperandStamp.row Q K M F0 v ctrl tick))
 (fit:derives G(Le tick(ArithmeticTypingRowDescent.carrier Q)))
 (geo:derives G(ArithmeticFusedOperandScene.scene Q F0 v ctrl(s 1)k E D u))
 (mix:derives G(ArithmeticFusedPathDeclarationApplicationSource.mixture Q M tick(Succ(s 1))E fn x C(o 0)cod ca0 av cb0 bv tr hc ha))
 (root:derives G(Eq(s 1)(w 3)))(level:derives G(ArithmeticDevelopedSourcePolicy.depth w))
 (loc:derives G(anchor X P0 w(addr 0)E(addr 2)(addr 3)(addr 4)(addr 5)))
 (caller:derives G(origin X(addr 0)E fn x C o))(ux br:term)
 (argument:derives G(ArithmeticDevelopedFiringAfterOffsets.operand X Z w addr x(o 0)(o 12)ux br))
 (selection:derives G(ArithmeticDevelopedFiringAfterOffsets.selection X w addr fn x o))
 (start:bounds G p(addr 4)ux br)(stop:bounds G p(s 1)(s 3)(s 5))
 (track:derives G(path p(key(addr 4)ux br)(key(s 1)(s 3)(s 5))))
 (source_head:derives G(Eq x(lam ann body)))
 (children:derives G(ArithmeticUniformSweepProvenance.call(ArithmeticFusedOccurrenceCopyPolicy.observed R P)p d old s r))
 (fr:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (checked:derives G(ArithmeticHereditaryNormalSetup.conditions K0))
 (contract:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)copy label0 flag))
 (selected:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape true(r 3))))
 (fired:derives G(Eq(r 9)(lam lamA lamB)))
 (entry:derives G(ArithmeticCapturedLowerEntry.row K0(ArithmeticCapturedLiteralEntry.slots(s 1)D z A B returned V ac ai bc bi)(r 3)xx hh yy ss))
 (result:derives G(ArithmeticTypedEnvironmentSyntax.typing K0(s 1)D returned V))
 (domain:derives G(ArithmeticCapturedBinderRows.row K(s 1)k u(o 0)raw0 script A))
 (product:derives G(Eq V(binary TPi L H)))(model_y:derives G(ArithmeticTypedSourceTransfer.models Y))
 (prices:derives G(ArithmeticRankedLookupInterfaces.grades Y(s 1)D L H ca i cb j)):
 derives G(rd(pars p)(s 1)(r 9)label0 i j).
Proof.
 assert(paid:derives G(ArithmeticFusedSelectedPathStart.funded X P0 w))by get authorization.
 pose(at0:=ArithmeticDevelopedRootOperand.with_address G X P0 w p addr fn x C o ux br(s 1)(s 3)(s 5)
  ltac:(get authorization)(and_left _ _ _ paid)loc root caller(and_right _ _ _ argument)start stop track).
 pose(N:=and_left _ _ _ at0);pose(cut:=and_left _ _ _ (and_right _ _ _ at0)).
 pose(depth:=transitivity _ _ _ _ level(successor _ _ _ (symmetry _ _ _ root))).
 pose(N0:=transitivity _ _ _ _ N depth).
 eapply(ArithmeticDevelopedRegisteredOperandCopy.selected_lambda G X Z P0 w U0 U1 D0 V0 T0 oh th fn x o E p s r d old F R P
 K F0 ST SR budget v ctrl tick k D u C cod ca0 av cb0 bv tr hc ha ann body raw0 script L H Y ca i cb j
 K0 z A B returned V ac ai bc bi xx hh yy ss copy label0 flag lamA lamB authorization resources stamp fit geo mix depth).
 - unfold ArithmeticSelectedStampStorage.sel;eapply ArithmeticFactTransport.transport;[|exact selection];eqs.
 - exact(and_right _ _ _ (and_right _ _ _ at0)).
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ argument)];eqs.
 - exact source_head.
 - exact children.
 - exact fr.
 - exact checked.
 - exact contract.
 - exact selected.
 - exact fired.
 - exact entry.
 - exact result.
 - exact domain.
 - exact product.
 - exact model_y.
 - exact prices.
Qed.
Theorem at_live_site G X Z P0 w U0 U1 D0 V0 T0 oh th fn x o addr p s r d old F R P
 K F0 ST SR budget v ctrl tick k D u C ann body raw0 script L H Y ca i cb j
 K0 z A B returned V ac ai bc bi xx hh yy ss copy label0 flag lamA lamB
 (E:=addr 1)(Q:=obs X)(M:=ArithmeticFusedSymbolicOffsetRoot.target F0 ST SR)
 (authorization:derives G(grant X Z P0 w U0 U1 D0 V0 T0 oh th))
 (resources:ArithmeticFusedPathDeclarationProductRanks.resources G Q K M F0 ST SR budget v ctrl)
 (stamp:derives G(ArithmeticFusedOperandStamp.row Q K M F0 v ctrl tick))
 (fit:derives G(Le tick(ArithmeticTypingRowDescent.carrier Q)))
 (geo:derives G(ArithmeticFusedOperandScene.scene Q F0 v ctrl(s 1)k E D u))
 (parent:derives G(ArithmeticFusedPathDeclarationApplicationSource.observed Q Q tick(Succ(s 1))E(app fn x)C))
 (root:derives G(Eq(s 1)(w 3)))(level:derives G(ArithmeticDevelopedSourcePolicy.depth w))
 (loc:derives G(anchor X P0 w(addr 0)E(addr 2)(addr 3)(addr 4)(addr 5)))
 (caller:derives G(origin X(addr 0)E fn x C o))(ux br:term)
 (argument:derives G(ArithmeticDevelopedFiringAfterOffsets.operand X Z w addr x(o 0)(o 12)ux br))
 (selection:derives G(ArithmeticDevelopedFiringAfterOffsets.selection X w addr fn x o))
 (start:bounds G p(addr 4)ux br)(stop:bounds G p(s 1)(s 3)(s 5))
 (track:derives G(path p(key(addr 4)ux br)(key(s 1)(s 3)(s 5))))
 (source_head:derives G(Eq x(lam ann body)))
 (children:derives G(ArithmeticUniformSweepProvenance.call(ArithmeticFusedOccurrenceCopyPolicy.observed R P)p d old s r))
 (fr:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (checked:derives G(ArithmeticHereditaryNormalSetup.conditions K0))
 (contract:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)copy label0 flag))
 (selected:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape true(r 3))))
 (fired:derives G(Eq(r 9)(lam lamA lamB)))
 (entry:derives G(ArithmeticCapturedLowerEntry.row K0(ArithmeticCapturedLiteralEntry.slots(s 1)D z A B returned V ac ai bc bi)(r 3)xx hh yy ss))
 (result:derives G(ArithmeticTypedEnvironmentSyntax.typing K0(s 1)D returned V))
 (domain:derives G(ArithmeticCapturedBinderRows.row K(s 1)k u(o 0)raw0 script A))
 (product:derives G(Eq V(binary TPi L H)))(model_y:derives G(ArithmeticTypedSourceTransfer.models Y))
 (prices:derives G(ArithmeticRankedLookupInterfaces.grades Y(s 1)D L H ca i cb j)):
 derives G(rd(pars p)(s 1)(r 9)label0 i j).
Proof.
 assert(paid:derives G(ArithmeticFusedSelectedPathStart.funded X P0 w))by get authorization.
 pose(at0:=ArithmeticDevelopedRootOperand.with_address G X P0 w p addr fn x C o ux br(s 1)(s 3)(s 5)
  ltac:(get authorization)(and_left _ _ _ paid)loc root caller(and_right _ _ _ argument)start stop track).
 pose(N:=and_left _ _ _ at0);pose(cut:=and_left _ _ _ (and_right _ _ _ at0)).
 pose(depth:=transitivity _ _ _ _ level(successor _ _ _ (symmetry _ _ _ root))).
 pose(N0:=transitivity _ _ _ _ N depth).
 pose(orig:=and_right _ _ _ (and_right _ _ _ at0)).
 pose(identity:=ArithmeticDevelopedSelectedOperandIdentity.at_firing G p s r d old F copy label0 flag lamA lamB K0(s 1)D z A B returned V ac ai bc bi xx hh yy ss checked fr contract selected fired entry result).
 pose(type_id:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ identity))).
 pose(domain_type:=transitivity _ _ _ _ (symmetry _ _ _ type_id)product).
 assert(source_typed:derives G(ArithmeticFusedCompactVariableOrigin.typed Q(Succ(s 1))E x(o 0))).
 { pose(ty:=and_left _ _ _ orig);apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ ty)| |exact(and_right _ _ _ ty)];eqs. }
 assert(signed:derives G(ArithmeticFusedSelectedTypedMark.row X Z(Succ(s 1))E x(o 0)(o 12)))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ argument)];eqs).
 assert(observed_domain:derives G(ArithmeticCapturedBinderRows.row K(s 1)k u(o 0)raw0 script(binary TPi L H))).
 { apply and_intro;[exact(and_left _ _ _ domain)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ domain)];eqs]. }
 pose(read0:=ArithmeticDevelopedCopiedOperandPrices.at_parent G X Z K F0 ST SR budget v ctrl tick(s 1)k E D u fn x(o 12)C(o 0)ann body raw0 script L H Y ca i cb j
   resources stamp fit geo parent signed ltac:(get authorization)source_typed source_head observed_domain model_y prices).
 assert(sel:derives G(ArithmeticSelectedStampStorage.sel Q(ArithmeticSelectedStampWitness.selections X)(w 0)(w 4)(app fn x)(label o)(w 7)))by
   (unfold ArithmeticSelectedStampStorage.sel;eapply ArithmeticFactTransport.transport;[|exact selection];eqs).
 pose(pass:=ArithmeticDevelopedRegisteredOperandCopy.at_caller G X Z P0 w U0 U1 D0 V0 T0 oh th fn x o E p s r d old F R P(Succ(s 1))i j
   authorization sel orig read0 children fr).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.point G(pars p)(s 1)(r 6)(r 7)(r 9)label0 i j (and_left _ _ _ identity)(and_left _ _ _ (and_right _ _ _ identity))pass).
Qed.
Theorem at_full_stamp G X Z P0 w U0 U1 D0 V0 T0 oh th fn x o addr p s r d old F R P
 K F0 ST SR budget v ctrl k D u C ann body raw0 script L H Y ca i cb j
 K0 z A B returned V ac ai bc bi xx hh yy ss copy label0 flag lamA lamB
 (E:=addr 1)(Q:=obs X)(M:=ArithmeticFusedSymbolicOffsetRoot.target F0 ST SR)
 (authorization:derives G(grant X Z P0 w U0 U1 D0 V0 T0 oh th))
 (resources:ArithmeticFusedPathDeclarationProductRanks.resources G Q K M F0 ST SR budget v ctrl)
 (stamp:derives G(ArithmeticFusedOperandStamp.row Q K M F0 v ctrl(ArithmeticTypingRowDescent.carrier Q)))
 (geo:derives G(ArithmeticFusedOperandScene.scene Q F0 v ctrl(s 1)k E D u))
 (root:derives G(Eq(s 1)(w 3)))(level:derives G(ArithmeticDevelopedSourcePolicy.depth w))
 (loc:derives G(anchor X P0 w(addr 0)E(addr 2)(addr 3)(addr 4)(addr 5)))
 (caller:derives G(origin X(addr 0)E fn x C o))(ux br:term)
 (argument:derives G(ArithmeticDevelopedFiringAfterOffsets.operand X Z w addr x(o 0)(o 12)ux br))
 (selection:derives G(ArithmeticDevelopedFiringAfterOffsets.selection X w addr fn x o))
 (start:bounds G p(addr 4)ux br)(stop:bounds G p(s 1)(s 3)(s 5))
 (track:derives G(path p(key(addr 4)ux br)(key(s 1)(s 3)(s 5))))
 (source_head:derives G(Eq x(lam ann body)))
 (children:derives G(ArithmeticUniformSweepProvenance.call(ArithmeticFusedOccurrenceCopyPolicy.observed R P)p d old s r))
 (fr:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (checked:derives G(ArithmeticHereditaryNormalSetup.conditions K0))
 (contract:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)copy label0 flag))
 (selected:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape true(r 3))))
 (fired:derives G(Eq(r 9)(lam lamA lamB)))
 (entry:derives G(ArithmeticCapturedLowerEntry.row K0(ArithmeticCapturedLiteralEntry.slots(s 1)D z A B returned V ac ai bc bi)(r 3)xx hh yy ss))
 (result:derives G(ArithmeticTypedEnvironmentSyntax.typing K0(s 1)D returned V))
 (domain:derives G(ArithmeticCapturedBinderRows.row K(s 1)k u(o 0)raw0 script A))
 (product:derives G(Eq V(binary TPi L H)))(model_y:derives G(ArithmeticTypedSourceTransfer.models Y))
 (prices:derives G(ArithmeticRankedLookupInterfaces.grades Y(s 1)D L H ca i cb j)):
 derives G(rd(pars p)(s 1)(r 9)label0 i j).
Proof.
 eapply(at_live_site G X Z P0 w U0 U1 D0 V0 T0 oh th fn x o addr p s r d old F R P
   K F0 ST SR budget v ctrl(ArithmeticTypingRowDescent.carrier Q)k D u C ann body raw0 script L H Y ca i cb j
   K0 z A B returned V ac ai bc bi xx hh yy ss copy label0 flag lamA lamB authorization resources stamp
   (ArithmeticOrderDeductions.reflexive _ _)geo _ root level loc caller ux br argument selection start stop track source_head children fr checked contract selected fired entry result domain product model_y prices).
Unshelve.
 assert(paid:derives G(ArithmeticFusedSelectedPathStart.funded X P0 w))by get authorization.
 pose(at0:=ArithmeticDevelopedRootOperand.with_address G X P0 w p addr fn x C o ux br(s 1)(s 3)(s 5)
  ltac:(get authorization)(and_left _ _ _ paid)loc root caller(and_right _ _ _ argument)start stop track).
 pose(depth:=transitivity _ _ _ _ (and_left _ _ _ at0)(transitivity _ _ _ _ level(successor _ _ _ (symmetry _ _ _ root)))).
 apply ArithmeticFusedSymbolicRecursiveTyping.initial;[get authorization|].
 pose(ty:=and_left _ _ _ caller);apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ ty))| |exact(and_left _ _ _ ty)];eqs.
Qed.
End ArithmeticDevelopedRegisteredOperandSite.
Print Assumptions ArithmeticDevelopedRegisteredOperandSite.at_source.
Print Assumptions ArithmeticDevelopedRegisteredOperandSite.at_live_site.
Print Assumptions ArithmeticDevelopedRegisteredOperandSite.at_full_stamp.
