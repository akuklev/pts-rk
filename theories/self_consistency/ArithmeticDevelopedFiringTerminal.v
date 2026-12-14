(** At the first application of the selected variable, a changing
    firing supplies both exact original operand grades. The same pair
    is available on its shifted operator in any observer that sees it. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBoundedQuantifierBlocks ArithmeticFusedSelectedTypedMarkWitness ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticHereditaryNormalSetup ArithmeticOffsetSubstitutionSetup
 ArithmeticRankedRedexCases ArithmeticOccurrenceRouteAlternatives ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFrame
 ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedCopiedSpineGrade ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedPathStart ArithmeticFusedPathDeclarationVariableLaw
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy ArithmeticDevelopedInertPath
 ArithmeticDevelopedFiringOrigin ArithmeticDevelopedFiringApplication ArithmeticDevelopedFiringBudget ArithmeticDevelopedFiringOperand ArithmeticDevelopedFiringDecrease
 ArithmeticDevelopedSelectedSpine ArithmeticDevelopedTerminalGrades ArithmeticDevelopedTerminalOffset ArithmeticTypedProductGrades ArithmeticDigitBounds
 ArithmeticDevelopedPathInvariant ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticUniformStampObservers ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFiringTerminal.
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
Lemma picked_ext p q k t(E:p 0=q 0)(F:p 1=q 1):chosen p k t=chosen q k t.
Proof.
 change(ArithmeticBoundedQuantifierBlocks.exists_block 1(p 0)(ArithmeticFusedOccurrenceCopyChoice.name(rr(fun j=>1+j)p)(rn(fun j=>1+j)k)(rn(fun j=>1+j)t)(Var 0))=
 ArithmeticBoundedQuantifierBlocks.exists_block 1(q 0)(ArithmeticFusedOccurrenceCopyChoice.name(rr(fun j=>1+j)q)(rn(fun j=>1+j)k)(rn(fun j=>1+j)t)(Var 0))).
 unfold ArithmeticFusedOccurrenceCopyChoice.name,rr;rewrite E,F;reflexivity.
Qed.
Definition origin G X Z w p s A:=forall K f z fn x T o uf ux bl br,
 mv G K f->(forall k,z k=rn f(wire(e0 X Z w p s)k))->node K(rx f X)z fn x T o uf ux bl br->
 derives K(chosen(box(rr f w))(rn f(s 3))fn)->derives K(Eq uf(rn f(s 5)))->derives K(Eq bl(rn f(w 6)))->
 derives K(reading(src(rx f X))(rn f(w 3))(rn f(w 5))(rn f(w 6))(o 3)(o 5))->
 derives K(ArithmeticTypedProductGrades.bounds(o 3)(o 5)(rn f(w 7)))->
 (forall q d m g h,derives K(md q)->derives K(entry q d m uf bl g h)->derives K(reading q m uf bl(o 3)(o 5)))->derives K(rename_formula f A).
Theorem at_origin G X Z P w Q U D V T oh th p q s n t l u a i j A
 (small:bounded A)(allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (b:bounds G p n t l)(app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))(go:origin G X Z w p s A):derives G A.
Proof.
 pose(e:=e0 X Z w p s). pose(head:=ArithmeticDevelopedFiringApplication.source G X Z P w Q U D V T oh th p q s n t l u a i j allow hit mp r op b app0 non lam).
 pose(was:=ArithmeticDevelopedFiringOperand.at_origin G X Z P w Q U D V T oh th p q s n t l u a i j allow hit mp r op b app0 non lam).
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ hit))). pose(pos:=and_right _ _ _ (and_left _ _ _ data)).
 pose(lim:=and_left _ _ _ (and_right _ _ _ hit)).
 assert(initial:bounds G p(s 4)(s 8)(s 9))by(repeat split;field lim).
 assert(tab:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field allow).
 pose(excl:=ArithmeticDevelopedInertPath.excludes G p q(cap e)(s 4)(s 8)(s 9)n t l u a r
 (ArithmeticDigitBounds.extend_left G(w 8)(ArithmeticFusedOccurrenceCopySpineDemand.carrier p))initial b(and_right _ _ _ (and_right _ _ _ hit))op lam).
 eapply(ArithmeticDevelopedSelectedSpine.at_copy G A X e(s 6)(pi(s 10)(s 11))(s 7)(s 8)(s 9)small ltac:(field allow)ltac:(field allow)
 (and_right _ _ _ (and_right _ _ _ tab))head(and_left _ _ _ (and_right _ _ _ data))(and_right _ _ _ (and_right _ _ _ pos))excl).
 intros K f z Y ext eq ey fn x T0 o uf ux bl br frame decl selected;subst Y.
 pose(v:=rr f w). pose(Y:=rx f X). pose(P1:=rp f P).
 pose(orig:=ArithmeticFusedOccurrenceCopySpineFrame.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 assert(old:derives K(original Y(rn f(s 0))(rn f(s 1))fn x T0 o))by(pose proof orig as h;rewrite(eq 1),(eq 2)in h;exact h).
 pose(pick:=and_left _ _ _ selected). pose proof(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ selected))))as eqT.
 pose proof(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ selected))))as eqL.
 assert(pick0:derives K(chosen(box v)(rn f(s 3))fn)).
 { pose proof pick as picked;change(derives K(chosen(ArithmeticFusedOccurrenceCopySpineFoldSyntax.box z)(z 3)fn))in picked.
   rewrite(picked_ext (ArithmeticFusedOccurrenceCopySpineFoldSyntax.box z)(box v)(z 3)fn(eq 6)(eq 7)),(eq 3)in picked;exact picked. }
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
 eapply(go K f z fn x T0 o uf ux bl br ext eq frame pick0 term0 label0 rd).
 - assert(signed:derives K(ArithmeticFusedSelectedTypedMarkWitness.signed Y(rn f Z)(v 3)(rn f D)(v 5)(rn f V)(v 7)(v 6)(rn f oh)))by(field granted).
   refine(ArithmeticDevelopedTerminalGrades.from_read K(src Y)Zero(v 3)(v 5)(v 6)(v 7)(rn f oh)(o 3)(o 5)(and_left _ _ _ observers)_ rd).
   exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ signed)))).
 - intros dest d level g h model row;eapply(ArithmeticDevelopedTerminalOffset.at_operand K Y P1 v dest _ _ _ _ _ _ fn x T0 o uf bl d level g h check(and_left _ _ _ observers)model machine law ltac:(field granted)at0 old pick0 lambda term0 label0 row).
Qed.
End ArithmeticDevelopedFiringTerminal.
Print Assumptions ArithmeticDevelopedFiringTerminal.at_origin.
