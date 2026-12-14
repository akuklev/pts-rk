(** At a selected source variable the original lookup determines its
    classifier even when the caller did not register any product shape.
    Transport the replacement's product along the declaration shift and
    the retained prefix. Both shifts are checked in their actual tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkRules ArithmeticTypedOffsetPrefix ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax ArithmeticSelectedLambdaComparison ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFusedPathDeclarationSelectedCall ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedSelectedPathLambda
 ArithmeticFactTransport ArithmeticRankStampNodes ArithmeticRankStampChildren ArithmeticDigitBounds ArithmeticCallBounds ArithmeticPairDeductions ArithmeticRankStampWitness ArithmeticSourceModelWitnesses
 ArithmeticHereditaryNormalSetup ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDiscreteOrder ArithmeticFusedOccurrenceCopySweepCode.
From PTSrk.SelfConsistency Require Import ArithmeticFusedPathDeclarationVariableLaw ArithmeticFusedPathDeclarationLookupOffset ArithmeticDevelopedDeclarationLink ArithmeticDevelopedCertifiedShift ArithmeticDevelopedDomainGap ArithmeticTypedSourceTransfer ArithmeticTypingOffsetSetup ArithmeticSelectedDeclarationTransport ArithmeticNormalizedProgram ArithmeticSourceStageSelection.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodeView ArithmeticFusedPathDeclarationRecoveredProduct
 ArithmeticFusedSelectedIndexedPosition ArithmeticFusedPathDeclarationSelectedQuery ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedSelectedQuerySource ArithmeticOffsetSubstitutionSetup ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkTable
 ArithmeticFusedOccurrenceCopyHead ArithmeticTreeDeductions.
Module ArithmeticDevelopedSelectedLeafClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi).
Local Abbreviation width:=ArithmeticFusedSelectedTypedMark.width. Local Abbreviation receipt:=ArithmeticFusedPathDeclarationProductReceipt.receipt.
Local Abbreviation srt:=(unary TSort). Local Abbreviation input:=ArithmeticFusedPathDeclarationVariableLaw.input.
Local Abbreviation shift:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation declared:=ArithmeticDevelopedDeclarationLink.declared.
Local Ltac parts H := ea_project H.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law0 := ea_transport m h law0.

Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation pi_ren:=ArithmeticFusedPathDeclarationRecoveredProduct.product_ren.
Lemma shifted_product G k V Y (op:derives G(shift k V Y))(hd:derives G(prod V)):derives G(prod Y).
Proof.
 eapply(ArithmeticDevelopedCertifiedShift.open_witness G k V Y _ op);intros J f R more data;rewrite pi_ren.
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 J(rn f V)_ ltac:(take more hd pi_ren));intros K g A B next shape;rewrite pi_ren.
 pose(W:=ArithmeticDevelopedCertifiedShift.size(rn f k)(rn f V)(rn f Y)).
 pose proof(next _ (and_right _ _ _ data))as row;rewrite ArithmeticCheckerFacts.fact_rename in row.
 assert(raw:derives K(ArithmeticCheckerFacts.fact(rn g R)(Succ(rn g W))Shift[rn g(rn f k);pi A B;rn g(rn f Y)]))by(eapply ArithmeticFactTransport.transport;[|exact row];eqs).
 pose(view:=ArithmeticShiftNodeView.node_view K ArithmeticBinaryConstructors.PiNode(rn g W)(rn g R)(rn g(rn f k))A B(rn g(rn f Y))ltac:(take next (and_left _ _ _ data) ArithmeticCheckerFacts.model_rename)raw).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view];unfold ArithmeticQuantifierBlocks.raise;rewrite pi_ren;eapply ArithmeticFusedPathDeclarationRecoveredProduct.put;eapply and_left;apply here.
Qed.
Lemma at_name G X w N E d name U V (M:derives G(ready X))(start:derives G(Eq(w 0)(Succ(w 3))))
 (link:derives G(declared(obs X)(w 3)(w 4)(w 1)V))(product:derives G(prod V))
 (depth0:derives G(Eq N(Add(w 0)d)))(pre0:derives G(pre(prefixes X)(w 0)(w 1)d E))
 (fn:derives G(ty(obs X)N E(var name)U))(number:derives G(num(obs X)name(Add(w 4)d))):derives G(prod U).
Proof.
 pose(inc:=addition_left _ _ _ d start).
 assert(prefix:derives G(pre(prefixes X)(Succ(w 3))(w 1) d  E)).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ pre0)];eqs|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ pre0))|apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pre0)))]]].
  eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pre0)))];eqs. }

 pose(frame:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))).
 pose(incl:=and_left _ _ _ (and_right _ _ _ frame)).
 pose(depth:=transitivity _ _ _ _ depth0 inc).
 assert(subj:derives G(ty(obs X)(Add(Succ(w 3)) d) E (var name) U))by(eapply ArithmeticFactTransport.transport;[|exact fn];eqs).
 pose(sc:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 fn);pose(nmax:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 fn).
 pose(bnd:=transitive _ _ _ _ (right_equality _ _ _ _ (symmetry _ _ _ depth0)(ArithmeticDigitBounds.extend_left G(w 0) d))(transitive _ _ _ _ nmax(and_right _ _ _ (and_right _ _ _ frame)))).
 eapply(ArithmeticDevelopedDeclarationLink.open_link G(obs X)(w 3)(w 4)(w 1)V _ link);intros J f Y g more data.
 rewrite pi_ren.
 pose(P:=prefixes(ren f X));pose(Q:=obs(ren f X)).
 pose proof(more _ frame)as frm;rewrite ArithmeticSelectedDeclarationTransport.frame_ren in frm.
 pose(ip:=and_left _ _ _ (and_right _ _ _ frm)).
 pose(lk:=ArithmeticTypedSourceTransfer.numeric J Q _ Lookup _ ip(and_left _ _ _ data)).
 pose(typed:=ArithmeticTypedSourceTransfer.auxiliary J Q _ ArithmeticNormalizedProgram.Typing _ ip(and_left _ _ _ (and_right _ _ _ data))).
 pose proof(more _ subj)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in ty0.
 pose proof(more _ (and_left _ _ _ M))as mm;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in mm.
 pose(op:=ArithmeticFusedPathDeclarationLookupOffset.lookup_at J P Q(Succ(rn f(w 3)))(rn f(w 1))(rn f d)(rn f E)(rn f(w 4))(rn f name)Y(srt g)(rn f U)
 (and_left _ _ _ frm)(ArithmeticTypedSourceTransfer.joint _ _ mm)(more _ bnd)(ArithmeticSelectedDeclarationTransport.enough _ _ _ _ frm(more _ sc))
 ltac:(take more prefix ArithmeticTypedOffsetPrefix.state_rename)lk typed ty0 ltac:(take more number ArithmeticWorkerBodyLabelledLambda.number_rename)).
 exact(ArithmeticFusedPathDeclarationRecoveredProduct.preserve J P Zero(rn f d)Y(rn f U)(and_left _ _ _ frm)op
  (shifted_product J(rn f(w 4))(rn f V)Y(and_right _ _ _ (and_right _ _ _ data))ltac:(take more product pi_ren))).
Qed.
Theorem selected G X P w N E d k n x t U V (M:derives G(ready X))(start:derives G(Eq(w 0)(Succ(w 3))))
 (link:derives G(declared(obs X)(w 3)(w 4)(w 1)V))(product:derives G(prod V))
 (loc:derives G(anchor X P w N E d k n x))(copies:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))
 (sel:derives G(pick(box w)k t))(typed:derives G(ty(obs X)N E t U)):derives G(prod U).
Proof.
 eapply(ArithmeticFusedPathDeclarationSelectedQuery.named G(obs X)(box w)N E k t U _ (and_left _ _ _ M)copies sel typed).
 intros J f name more eq seen;rewrite pi_ren.
 pose(Y:=ren f X);pose(v:=rr f w);pose(state:=and_right _ _ _ loc).
 assert(ty0:derives J(ty(obs Y)(rn f N)(rn f E)(var name)(rn f U))).
 { pose proof(more _ typed)as z;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in z;eapply ArithmeticFactTransport.transport;[|exact z];eqs. }
 assert(nn:derives J(num(obs Y)name(Add(v 4)(rn f d))))by(eapply ArithmeticFactTransport.transport;[|exact seen];repeat first[split|exact tt|apply eq_reflexivity|exact(more _ (and_left _ _ _ loc))]).
 exact(at_name J Y v(rn f N)(rn f E)(rn f d)name(rn f U)(rn f V)ltac:(take more M ArithmeticSelectedStampLeaves.ready_ren)(more _ start)
 ltac:(take more link ArithmeticDevelopedDeclarationLink.declared_ren)ltac:(take more product pi_ren)(more _ (and_left _ _ _ state))ltac:(take more (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ state))) ArithmeticTypedOffsetPrefix.state_rename)ty0 nn).
Qed.
End ArithmeticDevelopedSelectedLeafClassifier.
Print Assumptions ArithmeticDevelopedSelectedLeafClassifier.selected.
