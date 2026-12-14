(** A sweep of the indexed copy projects to the selected call, whose actual
    beta substitution has the strict, original domain grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBoundedQuantifierBlocks ArithmeticFusedSelectedTypedMarkWitness ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticHereditaryNormalSetup ArithmeticOffsetSubstitutionSetup
 ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexCases ArithmeticOccurrenceRouteAlternatives ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFrame
 ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedCopiedSpineGrade ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedPathStart ArithmeticFusedPathDeclarationVariableLaw
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy ArithmeticDevelopedInertPath
 ArithmeticDevelopedFiringOrigin ArithmeticDevelopedFiringApplication ArithmeticDevelopedFiringBudget ArithmeticDevelopedFiringOperand ArithmeticDevelopedFiringDecrease
 ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticOffsetGradeRecovery ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticRankedRedexProgram ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticDevelopedSweptSelection ArithmeticDevelopedSpineSweepDemand ArithmeticDevelopedFiringTerminal ArithmeticDevelopedTerminalContractum ArithmeticDevelopedSelectedContractum ArithmeticDevelopedSelectedSpine ArithmeticDevelopedTerminalGrades ArithmeticDevelopedTerminalOffset ArithmeticTypedProductGrades ArithmeticDigitBounds
 ArithmeticDevelopedPathInvariant ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticUniformStampObservers ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFiringSpineContractum.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation md:=ArithmeticRankedRedexCases.model_at. Local Abbreviation entry:=ArithmeticRankedRedexCases.entry.
Local Abbreviation facts:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node.
Local Abbreviation e0:=ArithmeticDevelopedFiringBudget.settings. Local Abbreviation wire:=ArithmeticFusedSelectedQueryPolicy.wire. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation chosen:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation cap:=ArithmeticFusedCopiedSpineGrade.carrier.
Local Abbreviation pi:=(binary TPi). Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.contractum.
Definition settings(e pass:nat->term)n i:=match i with 24=>pass 0|25=>pass 1|26=>pass 2|27=>pass 3|28=>pass 4|29=>pass 5|30=>n|_=>e i end.
Definition callback G X w (s pass:nat->term) A:=forall K f fn x C o uf ux bl br y b,mv G K f->
 derives K(original(rx f X)(rn f(s 0))(rn f(s 1))fn x C o)->derives K(chosen(box(rr f w))(rn f(s 3))fn)->
 derives K(Eq uf(rn f(s 5)))->derives K(Eq bl(rn f(w 6)))->derives K(ArithmeticTypedProductGrades.bounds(o 3)(o 5)(rn f(w 7)))->
 derives K(run(rr f pass)(rn f(s 4))uf ux bl br y b(o 3))->derives K(rename_formula f A).
Theorem at_sweep G X Z P w Q U D V T oh th p q s n t l u a i j pass output mark A
 (small:bounded A)(allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (b:bounds G p n t l)(app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))(table:derives G(tables pass))(edge:derives G(seen pass(s 4)(s 8)(s 9)output mark))(go:callback G X w s pass A):derives G A.
Proof.
 pose(e:=settings(e0 X Z w p s)pass(s 4)). pose(head:=ArithmeticDevelopedFiringApplication.source G X Z P w Q U D V T oh th p q s n t l u a i j allow hit mp r op b app0 non lam).
 pose(was:=ArithmeticDevelopedFiringOperand.at_origin G X Z P w Q U D V T oh th p q s n t l u a i j allow hit mp r op b app0 non lam).
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ hit))). pose(pos:=and_right _ _ _ (and_left _ _ _ data)).
 pose(lim:=and_left _ _ _ (and_right _ _ _ hit)).
 assert(initial:bounds G p(s 4)(s 8)(s 9))by(repeat split;field lim).
 assert(tab:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field allow).
 pose(excl:=ArithmeticDevelopedInertPath.excludes G p q(cap e)(s 4)(s 8)(s 9)n t l u a r
 (ArithmeticDigitBounds.extend_left G(w 8)(ArithmeticFusedOccurrenceCopySpineDemand.carrier p))initial b(and_right _ _ _ (and_right _ _ _ hit))op lam).
 eapply(ArithmeticDevelopedSweptSelection.at_copy G A small X e(s 6)(pi(s 10)(s 11))(s 7)(s 8)(s 9)output mark ltac:(field allow)ltac:(field allow)
 (and_right _ _ _ (and_right _ _ _ tab))head(and_left _ _ _ (and_right _ _ _ data))(and_right _ _ _ (and_right _ _ _ pos))excl table edge).
 intros K f z Y ext eq ey fn x T0 o uf ux bl br frame decl selected;subst Y.
 pose(v:=rr f w). pose(Y:=rx f X). pose(P1:=rp f P).
 pose(orig:=ArithmeticFusedOccurrenceCopySpineFrame.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 assert(old:derives K(original Y(rn f(s 0))(rn f(s 1))fn x T0 o))by(pose proof orig as h;rewrite(eq 1),(eq 2)in h;exact h).
 pose(pick:=and_left _ _ _ selected). pose proof(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ selected))))as eqT.
 pose proof(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ selected))))as eqL.
 assert(pick0:derives K(chosen(box v)(rn f(s 3))fn)).
 { pose proof pick as picked;change(derives K(chosen(ArithmeticFusedOccurrenceCopySpineFoldSyntax.box z)(z 3)fn))in picked.
   rewrite(ArithmeticDevelopedFiringTerminal.picked_ext (ArithmeticFusedOccurrenceCopySpineFoldSyntax.box z)(box v)(z 3)fn(eq 6)(eq 7)),(eq 3)in picked;exact picked. }
 assert(term0:derives K(Eq uf(rn f(s 5))))by(rewrite(eq 4)in eqT;exact eqT).
 assert(label0:derives K(Eq bl(v 6)))by(rewrite(eq 5)in eqL;exact eqL).
 pose proof(ext _ allow)as granted;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in granted.
 pose proof(ext _ (and_left _ _ _ pos))as at0;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in at0.
 assert(observers:derives K(ArithmeticDevelopedSourceChecks.models Y v))by(field granted).
 assert(check:derives K(ArithmeticHereditaryNormalSetup.conditions(obs Y)))by(field granted).
 assert(law:derives K(ArithmeticFusedPathDeclarationVariableLaw.law Y v))by(field granted).
 assert(lambda:derives K(shape true(v 5)))by(lift ext was ArithmeticFusedOccurrenceCopyHead.shape_ren).
 pose(machine:=and_right _ _ _ (and_right _ _ _ observers)).
 pose(rd:=ArithmeticDevelopedTerminalGrades.terminal K Y P1 v _ _ _ _ _ _ fn x T0 o check machine law at0 old pick0 lambda).
 assert(signed:derives K(ArithmeticFusedSelectedTypedMarkWitness.signed Y(rn f Z)(v 3)(rn f D)(v 5)(rn f V)(v 7)(v 6)(rn f oh)))by(field granted).
 pose(prices:=ArithmeticDevelopedTerminalGrades.from_read K(src Y)Zero(v 3)(v 5)(v 6)(v 7)(rn f oh)(o 3)(o 5)(and_left _ _ _ observers)
 (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ signed))))rd).
 intros J h out lab move physical. pose(g:=fun k=>h(f k)). pose(both:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ ext move).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(move _ old)as og;unfold Y in og;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticSelectedStampWitness.ren_comp,!rename_term_comp in og.
 pose proof(move _ pick0)as pk;rewrite ArithmeticFusedOccurrenceCopyChoice.picked_ren,rename_term_comp in pk.
 assert(ch:derives J(chosen(box(rr g w))(rn g(s 3))(rn h fn))).
 { rewrite <-(ArithmeticDevelopedFiringTerminal.picked_ext (rr h(box v))(box(rr g w))(rn g(s 3))(rn h fn) (rename_term_comp (w 8) h f)(rename_term_comp (w 9) h f));exact pk. }
 pose proof(move _ term0)as et;cbn[rename_formula]in et;rewrite rename_term_comp in et.
 pose proof(move _ label0)as el;change(derives J(Eq(rn h bl)(rn h(rn f(w 6)))))in el;rewrite rename_term_comp in el.
 pose proof(both _ allow)as granted1;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in granted1.
 pose proof(both _ (and_left _ _ _ pos))as at1;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in at1.
 pose proof(both _ was)as islambda;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in islambda.
 pose proof(both _ table)as tables1;unfold tables in tables1;rewrite ArithmeticLiftedPassProgram.model_ren in tables1.
 assert(step:derives J(seen(rr g pass)(rn g(s 4))(app(rn h uf)(rn h ux))(tag(rn h(o 5))(rn h bl)(rn h br))out lab)).
 { unfold ArithmeticDevelopedSpineSweepDemand.edge,seen,ArithmeticDevelopedSpineSweepDemand.grid,rr in physical.
   rewrite ArithmeticBinaryConstructors.binary_rename in physical;unfold tag in physical|-*;rewrite !ArithmeticCallSyntax.pair_rename in physical.
   change(derives J(ArithmeticLiftedPassProgram.fact(rn h(z 25))(rn h(z 24))(rn h(z 30))(app(rn h uf)(rn h ux))(tag(rn h(o 5))(rn h bl)(rn h br))out lab))in physical.
   rewrite(eq 30),(eq 24),(eq 25),!rename_term_comp in physical;exact physical. }
 pose(real:=ArithmeticDevelopedTerminalContractum.at_selection J(rx g X)(rn g Z)(rp g P)(rr g w)(rn g Q)(rn g U)(rn g D)(rn g V)(rn g T)(rn g oh)(rn g th)
 (rn g(s 0))(rn g(s 1))(rn g(s 2))(rn g(s 3))(rn g(s 4))(rn g(s 5))(rn h fn)(rn h x)(rn h T0)(rr h o)(rn h uf)(rn h bl)(rn h ux)(rn h br)(rr g pass)(rn g(s 4))out lab
 granted1 at1 og ch islambda et el tables1 step).
 pose proof(move _ prices)as pr;unfold ArithmeticTypedProductGrades.bounds in pr;cbn[rename_formula rename_term]in pr;change(v 7)with(rn f(w 7))in pr;rewrite !rename_term_comp in pr.
 exact(go J g (rn h fn)(rn h x)(rn h T0)(rr h o)(rn h uf)(rn h ux)(rn h bl)(rn h br)out lab both og ch et el pr real).
Qed.
Theorem at_initial G X Z P w Q U D V T oh th p q s n t l u a i j A
 (small:bounded A)(allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (models:derives G(ArithmeticUniformStampObservers.models p))(ready:derives G(ArithmeticLiftedPassStorage.ready p q))(sweep:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (bounded_input:bounds G p n t l)(application:derives G(shape false t))(non:derives G(Not(shape true t)))(lambda:derives G(shape true u))
 (start:derives G(Eq(key n t l)(key(s 4)(s 8)(s 9))))(go:callback G X w s(ArithmeticLiftedPassStorage.fields p)A):derives G A.
Proof.
 eapply(at_sweep G X Z P w Q U D V T oh th p q s n t l u a i j (ArithmeticLiftedPassStorage.fields p)u a A small allow hit models ready sweep bounded_input application non lambda).
 - do 3 eapply and_right;exact ready.
 - pose(pair:=ArithmeticPairDeductions.second _ _ _ _ _ start).
   eapply ArithmeticFactTransport.transport;[|exact sweep];repeat first[split|exact tt|apply eq_reflexivity|eapply ArithmeticPairDeductions.first;exact start|eapply ArithmeticPairDeductions.first;exact pair|eapply ArithmeticPairDeductions.second;exact pair].
 - exact go.
Qed.
End ArithmeticDevelopedFiringSpineContractum.
Print Assumptions ArithmeticDevelopedFiringSpineContractum.at_sweep.
Print Assumptions ArithmeticDevelopedFiringSpineContractum.at_initial.
