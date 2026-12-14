(** The nonselected variable at the bottom of the original application
    spine stays variable-headed through the actual offsets and pass. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampWitness
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopySpineFoldSyntax
 ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedOccurrenceCopySpineLocate
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineSweep ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedCopiedSpineGrade
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticUniformStampObservers ArithmeticLiftedPassRows ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors
 ArithmeticDevelopedQueryPath ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetContractum ArithmeticDevelopedPrefixDemand ArithmeticDevelopedSpineSweepDemand
 ArithmeticDevelopedInertPath ArithmeticDevelopedSweptInert ArithmeticDevelopedPhysicalSpineReturn ArithmeticDevelopedPrefixedSpineFrame
 ArithmeticDevelopedFiringBudget ArithmeticDevelopedPrefixParameters ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSelectedInertReturn.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticDevelopedPrefixDemand.observer. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation cap:=ArithmeticDevelopedSweptInert.capacity. Local Abbreviation motive:=ArithmeticDevelopedSweptInert.motive. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box. Local Abbreviation decl:=ArithmeticFusedOccurrenceCopySpineDeclaration.decl.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation label:=ArithmeticFusedSelectedApplication.label. Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation demand:=ArithmeticDevelopedPrefixDemand.demand_at. Local Abbreviation reply:=ArithmeticDevelopedPhysicalSpineReturn.reply.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation grid:=ArithmeticDevelopedSpineSweepDemand.grid.
Local Abbreviation chosen:=ArithmeticFusedOccurrenceCopySpineTerminal.selected. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.

Lemma through_offsets G p D n t l m u a (room:derives G(Le(rank p)D))(start:bounds G p n t l)(stop:bounds G p m u a)
 (path:derives G(ArithmeticDevelopedOffsetPrefix.path p(ArithmeticFusedOccurrenceCopyTree.key n t l)(ArithmeticFusedOccurrenceCopyTree.key m u a)))
 (seed:derives G(inert D t)):derives G(inert D u).
Proof.
 eapply(ArithmeticDevelopedOffsetInduction.along G ArithmeticDevelopedInertPath.predicate p D Zero n t l m u a start stop path seed).
 intros J f ext K g s next fit shifted old.
 pose proof(next _ (ext _ room))as bound;cbn[rename_formula]in bound;rewrite !ArithmeticUniformStampObservers.rank_ren in bound.
 eapply ArithmeticDevelopedInertPath.offset;[exact(transitive _ _ _ _ (fit 5 ltac:(lia))bound)|exact(transitive _ _ _ _ (fit 6 ltac:(lia))bound)|
 exact(transitive _ _ _ _ (fit 4 ltac:(lia))bound)|eapply and_left;do 2 eapply and_right;exact shifted|exact old].
Qed.

Lemma inert_reply G A small e t T l u a (room:derives G(Le(rank(obs e))(cap e)))(table:derives G(tables(grid e)))
 (seed:derives G(inert(cap e)u)):reply G e t T l u a(motive A small).
Proof.
 intros J f F L ext src dst path K g y b next step.
 pose proof(ext _ room)as width;cbn[rename_formula]in width;rewrite ArithmeticUniformStampObservers.rank_ren in width.
 pose proof(ext _ seed)as initial;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in initial.
 pose(after:=through_offsets J(obs(rr f e))(cap(rr f e))(rn f(e 31))(rn f u)(rn f a)(rn f(e 30))F L width src dst path initial).
 pose proof(next _ after)as sweep;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in sweep.
 pose proof(next _ (ext _ table))as fits;unfold tables in fits;rewrite !ArithmeticLiftedPassProgram.model_ren in fits.
 apply or_left,ArithmeticDevelopedSweptInert.record.
 eapply(ArithmeticFusedOccurrenceCopySpineSweep.move K(cap(rr g(rr f e)))(grid(rr g(rr f e)))((rr g(rr f e))30)(rn g F)(rn g L)y b);[exact fits|apply ArithmeticAdditionCancellation.extend_right|exact step|exact sweep].
Qed.

Definition selected G R X e:=forall J f z Y,mv G J f->(forall i,z i=rn f(e i))->Y=rx f X->
 forall fn x T o uf ux bl br,node J Y z fn x T o uf ux bl br->derives J(decl Y(z 1)(z 2)fn(pi(o 0)(o 1)))->
 derives J(chosen Y(z 1)(z 2)(box z)(z 3)(z 4)(z 5)fn(pi(o 0)(o 1))uf bl)->reply J z(app fn x)T(label o)(app uf ux)(tag(o 5)bl br)R.

Theorem terminal G A small X e (room:derives G(Le(rank(obs e))(cap e)))(tab:derives G(tables(grid e)))
 (go:selected G(motive A small)X e):ArithmeticDevelopedPhysicalSpineReturn.terminal G(motive A small)X e.
Proof.
 intros J f z Y ext coords same fn x T o uf ux bl br frame declaration choice.
 assert(rows:derives J(demand(motive A small)z(app fn x)T(label o)(app uf ux)(tag(o 5)bl br))).
 { eapply or_elim;[exact choice| |].
   - apply ArithmeticDevelopedPhysicalSpineReturn.request,inert_reply.
     + apply under;pose proof(ext _ room)as width;cbn[rename_formula]in width;rewrite ArithmeticUniformStampObservers.rank_ren in width.
       unfold obs,cap,rank,rr in width|-*;repeat rewrite coords;exact width.
     + apply under;pose proof(ext _ tab)as ts;unfold tables in ts;rewrite ArithmeticLiftedPassProgram.model_ren in ts;unfold tables,grid;repeat rewrite coords;exact ts.
     + destruct frame as [orig fn0 arg left right source joined].
       eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;eapply transitive;[exact(ArithmeticFusedCopiedSpineGrade.covered _ z _ _ _ _ joined)|apply ArithmeticDigitBounds.extend_left]|].
       apply ArithmeticFusedOccurrenceCopySpineLocate.from_atom;[eapply and_left;apply here|apply under;eapply transitive;[exact(ArithmeticFusedCopiedSpineGrade.covered _ z _ _ _ _ left)|apply ArithmeticDigitBounds.extend_left]].
   - apply ArithmeticDevelopedPhysicalSpineReturn.request.
     match goal with |-reply (?H::?K) _ _ _ _ _ _ _=>pose(m:=fun B (p:derives G B)=>under K H _ (ext _ p));
       exact(go _ f z Y m coords same fn x T o uf ux bl br(ArithmeticFusedOccurrenceCopySpineFold.weaken K H Y z fn x T o uf ux bl br frame)(under _ _ _ declaration)(here K H))end. }
 intros K g F L next src dst path I h y b last step.
 pose proof(next _ rows)as ds;rewrite ArithmeticDevelopedPrefixDemand.demand_ren_at in ds.
 pose(opened:=ArithmeticDevelopedPrefixDemand.use_at K _ _ _ _ _ _ _ F L ds src dst path).
 pose proof(last _ opened)as ls;rewrite ArithmeticDevelopedSpineSweepDemand.line_ren in ls.
 exact(ArithmeticDevelopedSpineSweepDemand.use I _ _ _ _ _ _ _ y b ls step).
Qed.
End ArithmeticDevelopedSelectedInertReturn.
Print Assumptions ArithmeticDevelopedSelectedInertReturn.terminal.
