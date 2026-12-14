(** Use the retained original typing of the caller, its formation receipt,
    and the stamped copy of its actual child to purchase the endpoint read. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticSubstitutionCrossModel
 ArithmeticDevelopedCallerCopies ArithmeticDevelopedCallerFormation ArithmeticDevelopedFiringAfterOffsets ArithmeticDevelopedInsertedArgument
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceChecks ArithmeticDevelopedInsertionModels
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedIndexedPosition ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyTree
 ArithmeticDevelopedPhysicalOperand ArithmeticDevelopedPhysicalBody ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetContractum
 ArithmeticDevelopedOffsetInduction ArithmeticUniformStampObservers ArithmeticDevelopedSelectedContractum ArithmeticDevelopedComponentChecker
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets
 ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality ArithmeticLiftedPassProgram ArithmeticFusedSymbolicZeroSweepSyntax
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPhysicalOperandCaller.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation copy:=ArithmeticDevelopedFiringAfterOffsets.operand.
Local Abbreviation formed:=ArithmeticDevelopedCallerFormation.result. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation packet:=ArithmeticDevelopedInsertionModels.packet. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation rd:=ArithmeticTypedSourcePackets.read.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation fixed:=ArithmeticFusedSymbolicZeroSweepSyntax.same.

Definition seeded G n ar target:=forall J f B a L H j,mv G J f->packet J(rn f n)(rn f ar)B a L H j->derives J(rename_formula f target).
Lemma purchase G X Z P w Q U D V T oh th s fn x C o ar br target
 (gr:derives G(grant X Z P w Q U D V T oh th))(root:derives G(ArithmeticDevelopedSourcePolicy.depth w))
 (pos:derives G(anchor X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(cut:derives G(Le(Succ(s 3))(s 0)))
 (old:derives G(orig X(s 0)(s 1)fn x C o))(child:derives G(copy X Z w s x(o 0)(o 12)ar br))
 (formation:derives G(formed(obs X)(s 0)(s 1)x(o 1)(o 6)(o 7)C(o 5)))(go:seeded G(s 4)ar target):derives G target.
Proof.
 eapply(ArithmeticDevelopedCallerCopies.prepared_result G X Z P w Q U D V T oh th s fn x C o ar br target gr root pos cut old child formation).
 intros J f L H ext _ K g raised cod next _ _ I h ur l b total A B C0 D0 R N H0 S j more _ _ _ sub machine walk_cost walk supply prod.
 eapply(ArithmeticDevelopedInsertedArgument.seed I _ _ _ total l b j A B C0 D0 R N H0 S _ supply prod sub machine walk).
 intros W k moved receipt;repeat rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in receipt.
 exact(go W _ _ _ _ _ _(join _ _ _ _ _ (join _ _ _ _ _ (join _ _ _ _ _ ext next)more)moved)receipt).
Qed.

Theorem at_caller G X Z P w Q U D V T oh th s fn x C o ar br p q m F l t tag out label st uf mark K M x0 d z target
 (gr:derives G(grant X Z P w Q U D V T oh th))(root:derives G(ArithmeticDevelopedSourcePolicy.depth w))
 (pos:derives G(anchor X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(cut:derives G(Le(Succ(s 3))(s 0)))
 (old:derives G(orig X(s 0)(s 1)fn x C o))(child:derives G(copy X Z w s x(o 0)(o 12)ar br))
 (formation:derives G(formed(obs X)(s 0)(s 1)x(o 1)(o 6)(o 7)C(o 5)))
 (chosen:derives G(ArithmeticFusedOccurrenceCopyChoice.picked(box w)(s 3)fn))(head:derives G(ArithmeticFusedOccurrenceCopyHead.shape true(w 5)))
 (term0:derives G(Eq uf(s 5)))(stamp:derives G(Eq mark(w 6)))(bank:derives G(ArithmeticUniformStampObservers.models p))
 (f0:bounds G p(s 4)uf mark)(f1:bounds G p m F l)(left:derives G(path p(key(s 4)uf mark)(key m F l)))
 (a0:bounds G p(s 4)ar br)(a1:bounds G p m t tag)(right:derives G(path p(key(s 4)ar br)(key m t tag)))
 (mk:derives G(conditions K))(mm:derives G(conditions M))(prior:derives G(row K(s 4)(s 3)(s 5)x x0 d z))
 (fund:derives G(ArithmeticDevelopedComponentChecker.price M(rank p)))(cost:derives G(Le d(rank p)))
 (tab:derives G(tables q))(raw:derives G(model(q 3)(q 2)(Succ(q 3))))(fire:derives G(run(fields q t tag(o 3))F l m out label st))
 (go:ArithmeticDevelopedPhysicalOperand.residual G M m t(st 0)d target):
 ((derives G(nf M(Succ m)(st 3)) *
  (forall pass depth u a,derives G(tables pass)->derives G(seen pass depth(st 3)(st 6)u a)->derives G(fixed(st 3)(st 6)u a))) * derives G target)%type.
Proof.
 split;[exact(ArithmeticDevelopedPhysicalBody.at_caller G X Z P w Q U D V T oh th(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)fn x C o uf mark p m F l M q t tag out label st
   gr pos old chosen head term0 stamp bank f0 f1 left(ArithmeticTypedSourceTransfer.joint _ _ mm)fund fire)|].
 assert(models:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field gr).
 pose(machine:=and_right _ _ _ (and_right _ _ _ models)).
 pose(same:=ArithmeticSubstitutionCrossModel.unique G(syntax_bound K)(syntax_table K)(w 8)(w 9)(s 3)(s 5)x x0 ar
   (original_model _ _ mk)(and_left _ _ _ machine)(and_left _ _ _ prior)(and_left _ _ _ (and_right _ _ _ child))).
 assert(entry:derives G(rd K(s 4)ar d z))by(unfold rd;eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ prior)];repeat first[split|apply eq_reflexivity|exact same|exact tt]).
 eapply(purchase G X Z P w Q U D V T oh th s fn x C o ar br target gr root pos cut old child formation).
 intros J f B a L H j more seed.
 pose proof(more _ right)as track;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in track.
 pose proof(more _ fund)as fees;rewrite ArithmeticDevelopedComponentChecker.price_ren,ArithmeticUniformStampObservers.rank_ren in fees.
 pose proof(more _ cost)as paid;cbn[rename_formula]in paid;rewrite ArithmeticUniformStampObservers.rank_ren in paid.
 pose proof(more _ tab)as tq;unfold tables in tq;rewrite ArithmeticLiftedPassProgram.model_ren in tq.
 exact(ArithmeticDevelopedPhysicalOperand.at_prefix J(rename_parameters f K)(rename_parameters f M)(rr f p)(rr f q)(rn f(s 4))(rn f ar)(rn f br)B a L H
   (rn f m)(rn f t)(rn f tag)(rn f F)(rn f l)(rn f out)(rn f label)(rn f(o 3))(rr f st)j(rn f d)(rn f z)_
   ltac:(lift more mk conditions_rename)ltac:(lift more mm conditions_rename)ltac:(lift more entry ArithmeticTypedSourcePackets.read_rename)seed
   (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more a0)(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more a1)
   track fees paid tq ltac:(lift more raw model_rename)ltac:(lift more fire ArithmeticDevelopedPhysicalOperand.run_ren)
   (ArithmeticDevelopedPhysicalOperand.later _ _ _ _ _ _ _ _ _ more go)).
Qed.
End ArithmeticDevelopedPhysicalOperandCaller.
Print Assumptions ArithmeticDevelopedPhysicalOperandCaller.at_caller.
