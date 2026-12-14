(** At the first sweep of a registered application history, EA locates
    the selected variable's physical beta, after all preceding offsets. *)
From PTSrk.SelfConsistency Require Import EAProofTactics ArithmeticDevelopedCallerFormation ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticStampCopyProgram ArithmeticCheckerFacts ArithmeticFusedSelectedTypedMark ArithmeticDevelopedPrefixParameters ArithmeticDevelopedPrefixedSelection ArithmeticDevelopedPrefixDemand ArithmeticDevelopedPrefixedSpineFrame ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetContractum ArithmeticDevelopedOffsetSpineBeta.
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBoundedQuantifierBlocks ArithmeticFusedSelectedTypedMarkWitness ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticHereditaryNormalSetup ArithmeticOffsetSubstitutionSetup
 ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexCases ArithmeticOccurrenceRouteAlternatives ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFrame
 ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedCopiedSpineGrade ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedPathStart ArithmeticFusedPathDeclarationVariableLaw
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy ArithmeticDevelopedInertPath
 ArithmeticDevelopedFiringOrigin ArithmeticDevelopedFiringApplication ArithmeticDevelopedFiringBudget ArithmeticDevelopedFiringOperand ArithmeticDevelopedFiringDecrease
 ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticOffsetGradeRecovery ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticRankedRedexProgram ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticDevelopedSweptSelection ArithmeticDevelopedSpineSweepDemand ArithmeticDevelopedFiringTerminal ArithmeticDevelopedTerminalContractum ArithmeticDevelopedSelectedContractum ArithmeticDevelopedSelectedSpine ArithmeticDevelopedTerminalGrades ArithmeticDevelopedTerminalOffset ArithmeticTypedProductGrades ArithmeticDigitBounds
 ArithmeticDevelopedPathInvariant ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticUniformStampObservers ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticFusedSelectedApplication ArithmeticFormulaSubstitution ArithmeticSubstitutionComposition.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticFusedSelectedIndexedActivation ArithmeticDevelopedOperandAncestry ArithmeticFusedSelectedIndexedPath ArithmeticFusedSelectedIndexedQuery ArithmeticDevelopedRegisteredTyping.
Module ArithmeticDevelopedFiringAfterOffsets.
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
Local Abbreviation settings:=ArithmeticDevelopedPrefixParameters.settings. Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation obs0:=ArithmeticDevelopedPrefixDemand.observer. Local Abbreviation pre:=ArithmeticDevelopedPrefixDemand.path.
Definition callback G X w p (s pass:nat->term) m A:=forall K f fn x C o uf ux bl br,mv G K f->
 derives K(original(rx f X)(rn f(s 0))(rn f(s 1))fn x C o)->derives K(chosen(box(rr f w))(rn f(s 3))fn)->
 derives K(Eq uf(rn f(s 5)))->derives K(Eq bl(rn f(w 6)))->derives K(ArithmeticTypedProductGrades.bounds(o 3)(o 5)(rn f(w 7)))->
 forall J h F V L B y a,mv K J h->
 derives J(prefix(rr h(rr f p))(key(rn h(rn f(s 4)))(rn h uf)(rn h bl))(key(rn h(rn f m))F L))->
 derives J(prefix(rr h(rr f p))(key(rn h(rn f(s 4)))(rn h ux)(rn h br))(key(rn h(rn f m))V B))->
 derives J(run(rr h(rr f pass))(rn h(rn f m))F V L B y a(rn h(o 3)))->derives J(rename_formula h(rename_formula f A)).
Definition bounded_callback G X w p (s pass:nat->term) m A:=forall K f fn x C o uf ux bl br,mv G K f->
 derives K(original(rx f X)(rn f(s 0))(rn f(s 1))fn x C o)->derives K(chosen(box(rr f w))(rn f(s 3))fn)->
 derives K(Eq uf(rn f(s 5)))->derives K(Eq bl(rn f(w 6)))->derives K(ArithmeticTypedProductGrades.bounds(o 3)(o 5)(rn f(w 7)))->
 forall J h F V L B y a,mv K J h->bounds J(rr h(rr f p))(rn h(rn f(s 4)))(rn h uf)(rn h bl)->bounds J(rr h(rr f p))(rn h(rn f m))F L->
 derives J(prefix(rr h(rr f p))(key(rn h(rn f(s 4)))(rn h uf)(rn h bl))(key(rn h(rn f m))F L))->
 derives J(prefix(rr h(rr f p))(key(rn h(rn f(s 4)))(rn h ux)(rn h br))(key(rn h(rn f m))V B))->
 derives J(run(rr h(rr f pass))(rn h(rn f m))F V L B y a(rn h(o 3)))->derives J(rename_formula h(rename_formula f A)).
(** The terminal argument has its own original chart row and its own
    raw substitution and mark copy, at the caller's exact cutoff. *)
Definition operand X Z (w s:nat->term) x A l ux br:=
 And(ArithmeticFusedSelectedTypedMark.row X Z(s 0)(s 1)x A l)
    (ArithmeticOccurrenceCopyDescent.move(box w)(s 3)(s 5)(w 6)x l ux br).
Lemma operand_ren X Z w s x A l ux br h:rename_formula h(operand X Z w s x A l ux br)=
 operand(rx h X)(rn h Z)(rr h w)(rr h s)(rn h x)(rn h A)(rn h l)(rn h ux)(rn h br).
Proof. unfold operand;cbn[rename_formula];rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticOccurrenceCopyDescent.move_ren;reflexivity. Qed.
Definition selection X (w s:nat->term) fn x o:=ArithmeticSelectedStampStorage.sel(obs X)(ArithmeticSelectedStampWitness.selections X)(s 0)(s 3)(app fn x)(ArithmeticFusedSelectedApplication.label o)(w 7).
Definition receive (tracked:bool) G (guard:formula)(rest:Type):Type:=if tracked then derives G guard->rest else rest.
Definition signed_packet (tracked:bool)(item:(nat->nat)->term->term->(nat->term)->term->term->formula) G X Z w p (s pass:nat->term) m A:=forall K f fn x C o uf ux bl br,mv G K f->
 derives K(original(rx f X)(rn f(s 0))(rn f(s 1))fn x C o)->derives K(chosen(box(rr f w))(rn f(s 3))fn)->
 derives K(Eq uf(rn f(s 5)))->derives K(Eq bl(rn f(w 6)))->derives K(ArithmeticTypedProductGrades.bounds(o 3)(o 5)(rn f(w 7)))->
 derives K(ArithmeticDevelopedCallerFormation.result(obs(rx f X))(rn f(s 0))(rn f(s 1))x(o 1)(o 6)(o 7)C(o 5))->derives K(Le(Succ(rn f(s 3)))(rn f(s 0)))->
 derives K(operand(rx f X)(rn f Z)(rr f w)(rr f s)x(o 0)(o 12)ux br)->
 receive tracked K(item f fn x o ux br)(forall J h F V L B y a,mv K J h->bounds J(rr h(rr f p))(rn h(rn f(s 4)))(rn h uf)(rn h bl)->bounds J(rr h(rr f p))(rn h(rn f m))F L->
 bounds J(rr h(rr f p))(rn h(rn f(s 4)))(rn h ux)(rn h br)->bounds J(rr h(rr f p))(rn h(rn f m))V B->
 derives J(prefix(rr h(rr f p))(key(rn h(rn f(s 4)))(rn h uf)(rn h bl))(key(rn h(rn f m))F L))->
 derives J(prefix(rr h(rr f p))(key(rn h(rn f(s 4)))(rn h ux)(rn h br))(key(rn h(rn f m))V B))->
 derives J(run(rr h(rr f pass))(rn h(rn f m))F V L B y a(rn h(o 3)))->derives J(rename_formula h(rename_formula f A))).
Definition signed_using tracked G X Z w p s:=signed_packet tracked(fun f fn x o _ _=>selection(rx f X)(rr f w)(rr f s)fn x o)G X Z w p s.
Definition signed_callback:=signed_using false.
Definition right_entry X Z P w (s:nat->term)x o ux br:=ArithmeticFusedSelectedIndexedQuery.contents X Z P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)x(o 12)ux br(o 0)(o 3)(o 13).
Lemma right_entry_ren X Z P w s x o ux br f:rename_formula f(right_entry X Z P w s x o ux br)=right_entry(rx f X)(rn f Z)(rp f P)(rr f w)(rr f s)(rn f x)(rr f o)(rn f ux)(rn f br).
Proof. unfold right_entry;rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren;reflexivity. Qed.
Lemma right_entry_ext X Z P w v s x o ux br (eq:forall j,w j=v j):right_entry X Z P w s x o ux br=right_entry X Z P v s x o ux br.
Proof. apply ArithmeticFusedSelectedIndexedActivation.env,eq. Qed.
Definition rooted_callback G X Z P w p s:=signed_packet true(fun f fn x o ux br=>And(selection(rx f X)(rr f w)(rr f s)fn x o)
 (right_entry(rx f X)(rn f Z)(rp f P)(rr f w)(rr f s)x o ux br))G X Z w p s.
Theorem at_reached_prefix G X Z P w Q U D V T oh th p q s n t l u a i j pass mid raw label0 output mark A
 (small:bounded A)(allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (b:bounds G p n t l)(app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))(room:bounds G p mid raw label0)(past:derives G(prefix p(key(s 4)(s 8)(s 9))(key mid raw label0)))
 (table:derives G(tables pass))(edge:derives G(seen pass mid raw label0 output mark))(go:rooted_callback G X Z P w p s pass mid A):derives G A.
Proof.
 pose(e:=settings(e0 X Z w p s)p pass(s 4)mid). pose(head:=ArithmeticDevelopedFiringApplication.source G X Z P w Q U D V T oh th p q s n t l u a i j allow hit mp r op b app0 non lam).
 pose(was:=ArithmeticDevelopedFiringOperand.at_origin G X Z P w Q U D V T oh th p q s n t l u a i j allow hit mp r op b app0 non lam).
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ hit))). pose(pos:=and_right _ _ _ (and_left _ _ _ data)).
 pose(lim:=and_left _ _ _ (and_right _ _ _ hit)).
 assert(initial:bounds G p(s 4)(s 8)(s 9))by(repeat split;field lim).
 assert(tab:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field allow).
 pose(excl:=ArithmeticDevelopedInertPath.excludes G p q(cap e)(s 4)(s 8)(s 9)n t l u a r
 (ArithmeticDigitBounds.extend_left G(w 8)(ArithmeticFusedOccurrenceCopySpineDemand.carrier p))initial b(and_right _ _ _ (and_right _ _ _ hit))op lam).
 assert(selected0:derives G(ArithmeticDevelopedPrefixedSelection.lexical (w 7)(wire e)(s 6)(s 7))).
 { unfold ArithmeticDevelopedPrefixedSelection.lexical;rewrite (subst_term_ext (w 7) _ Var (ArithmeticFusedSelectedQueryPolicy.own_variable e)),subst_term_identity.
   exact(and_left _ _ _ (and_right _ _ _ pos)). }
 pose(route0:=ArithmeticDevelopedOperandAncestry.below(ArithmeticDevelopedOperandAncestry.for_source X w(s 2))(s 6)).
 pose(root_access:=ArithmeticDevelopedOperandAncestry.from_grant G X Z P w Q U D V T oh th(s 2)allow).
 assert(start_path:derives G(ArithmeticDevelopedOperandAncestry.visit route0(wire e 2)(s 6)(s 7))).
 { apply and_intro;[eapply ArithmeticFusedSelectedIndexedPath.pays;[exact pos|eapply ArithmeticDevelopedRegisteredTyping.at_node;[field allow|exact(and_left _ _ _ (and_right _ _ _ data))]]|exact(and_left _ _ _ (and_left _ _ _ data))]. }
 assert(enabled:derives G(ArithmeticDevelopedPrefixedSelection.guarded_node(Some route0)(w 7)(wire e)(s 6)(s 7))).
 { apply and_intro;[exact selected0|change(derives G(ArithmeticDevelopedOperandAncestry.at_node route0(wire e)(s 6)(s 7)));unfold ArithmeticDevelopedOperandAncestry.at_node;rewrite ArithmeticDevelopedOperandAncestry.own;apply and_intro;[exact start_path|apply ArithmeticOrderDeductions.reflexive]]. }
 eapply(ArithmeticDevelopedPrefixedSelection.at_tracked_product G (Some route0)(w 7)(ArithmeticHereditaryNormalSetup.syntax_bound(obs X))(ArithmeticHereditaryNormalSetup.syntax_table(obs X)) A small X e(s 6)(pi(s 10)(s 11))(s 7)(s 8)(s 9)raw label0 output mark ltac:(field allow)ltac:(field allow)
 (and_right _ _ _ (and_right _ _ _ tab))head(and_left _ _ _ (and_right _ _ _ data))(and_right _ _ _ (and_right _ _ _ pos))excl mp initial room past table edge (ArithmeticFusedPathDeclarationRecoveredProduct.put G _ (s 10)(s 11)(eq_reflexivity _ _))root_access(and_left _ _ _ (and_right _ _ _ tab))enabled).
 intros K f z Y ext eq ey fn x T0 o uf ux bl br frame product0 decl selected;subst Y.
 pose(v0:=rr f w). pose(Y:=rx f X). pose(P1:=rp f P).
 pose(orig:=ArithmeticFusedOccurrenceCopySpineFrame.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 assert(lex:derives K(selection Y v0(rr f s)fn x o)).
 { pose proof(and_left _ _ _ (and_right _ _ _ product0))as lex0;change(derives K(ArithmeticSelectedStampProgram.selected(z 22)(z 23)(z 1)(z 3)(app fn x)(ArithmeticFusedSelectedApplication.label o)(subst_term(ArithmeticFusedSelectedQueryPolicy.env z)(w 7)))) in lex0.
   assert(env0:forall i,ArithmeticFusedSelectedQueryPolicy.env z i=Var(f i))by(intro idx;unfold ArithmeticFusedSelectedQueryPolicy.env;rewrite eq;change(rn f(ArithmeticFusedSelectedQueryPolicy.env(wire e)idx)=Var(f idx));rewrite ArithmeticFusedSelectedQueryPolicy.own_variable;reflexivity).
   rewrite(subst_term_ext (w 7) _ _ env0),ArithmeticSubstitutionComposition.term_variables,(eq 22),(eq 23),(eq 1),(eq 3)in lex0.
   exact lex0. }
 assert(old:derives K(original Y(rn f(s 0))(rn f(s 1))fn x T0 o))by(pose proof orig as h;rewrite(eq 1),(eq 2)in h;exact h).
 assert(arg0:derives K(operand Y(rn f Z)v0(rr f s)x(o 0)(o 12)ux br)).
 { apply and_intro.
   - pose proof(ArithmeticFusedOccurrenceCopySpineFrame.argument _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame)as arg.
     rewrite(eq 0),(eq 1),(eq 2)in arg;exact arg.
   - pose proof(ArithmeticFusedOccurrenceCopySpineFrame.right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame)as cp.
     change(derives K(And(ArithmeticCheckerFacts.fact(z 7)(Succ(z 6))Substitute[z 3;z 4;x;ux])
       (ArithmeticStampCopyProgram.copied(z 9)(z 8)(z 5)(z 3)x(o 12)br)))in cp.
     rewrite(eq 3),(eq 4),(eq 5),(eq 6),(eq 7),(eq 8),(eq 9)in cp;exact cp. }
 assert(cut:derives K(Le(Succ(rn f(s 3)))(rn f(s 0)))).
 { pose proof(and_left _ _ _ (and_right _ _ _ selected))as c;rewrite(eq 1),(eq 3)in c;exact c. }
 pose(pick:=and_left _ _ _ selected). pose proof(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ selected))))as eqT.
 pose proof(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ selected))))as eqL.
 assert(pick0:derives K(chosen(box v0)(rn f(s 3))fn)).
 { pose proof pick as picked;change(derives K(chosen(ArithmeticFusedOccurrenceCopySpineFoldSyntax.box z)(z 3)fn))in picked.
   rewrite(ArithmeticDevelopedFiringTerminal.picked_ext (ArithmeticFusedOccurrenceCopySpineFoldSyntax.box z)(box v0)(z 3)fn(eq 6)(eq 7)),(eq 3)in picked;exact picked. }
 assert(term0:derives K(Eq uf(rn f(s 5))))by(rewrite(eq 4)in eqT;exact eqT).
 assert(bl0:derives K(Eq bl(v0 6)))by(rewrite(eq 5)in eqL;exact eqL).
 pose proof(ext _ allow)as granted;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in granted.
 pose proof(ext _ (and_left _ _ _ pos))as at0;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in at0.
 assert(observers:derives K(ArithmeticDevelopedSourceChecks.models Y v0))by(field granted).
 assert(check:derives K(ArithmeticHereditaryNormalSetup.conditions(obs Y)))by(field granted).
 assert(law:derives K(ArithmeticFusedPathDeclarationVariableLaw.law Y v0))by(field granted).
 assert(lambda:derives K(shape true(v0 5)))by(lift ext was ArithmeticFusedOccurrenceCopyHead.shape_ren).
 assert(visit0:derives K(ArithmeticDevelopedOperandAncestry.visit(ArithmeticDevelopedOperandAncestry.for_source Y v0(rn f(s 2)))(rn f(s 1))(app fn x)(ArithmeticFusedSelectedApplication.label o))).
 { pose proof(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ product0)))as h0.
   change(derives K(ArithmeticDevelopedOperandAncestry.visit(ArithmeticDevelopedOperandAncestry.applied route0 z)(z 2)(app fn x)(ArithmeticFusedSelectedApplication.label o)))in h0.
   rewrite(eq 2),(ArithmeticDevelopedOperandAncestry.at_env route0 e f z eq)in h0.
   unfold route0,ArithmeticDevelopedOperandAncestry.below,ArithmeticDevelopedOperandAncestry.for_source,ArithmeticDevelopedOperandAncestry.evaluate in h0;cbn [ArithmeticDevelopedOperandAncestry.ceiling ArithmeticDevelopedOperandAncestry.bank ArithmeticDevelopedOperandAncestry.context ArithmeticDevelopedOperandAncestry.subject ArithmeticDevelopedOperandAncestry.mark ArithmeticDevelopedOperandAncestry.depth]in h0.
   exact h0. }
 pose(right0:=ArithmeticDevelopedOperandAncestry.right_operand K Y(rn f Z)P1 v0(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(rn f(s 0))(rn f(s 1))(rn f(s 2))(rn f(s 3))(rn f(s 4))(rn f(s 5))fn x T0 o ux br
  granted at0 old visit0 lex(and_left _ _ _ arg0)(and_right _ _ _ arg0)).
 pose(machine:=and_right _ _ _ (and_right _ _ _ observers)).
 pose(rd:=ArithmeticDevelopedTerminalGrades.terminal K Y P1 v0 _ _ _ _ _ _ fn x T0 o check machine law at0 old pick0 lambda).
 assert(signed:derives K(ArithmeticFusedSelectedTypedMarkWitness.signed Y(rn f Z)(v0 3)(rn f D)(v0 5)(rn f V)(v0 7)(v0 6)(rn f oh)))by(field granted).
 pose(prices:=ArithmeticDevelopedTerminalGrades.from_read K(src Y)Zero(v0 3)(v0 5)(v0 6)(v0 7)(rn f oh)(o 3)(o 5)(and_left _ _ _ observers)
 (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ signed))))rd).
 intros J h raw1 lab1 move start stop prior I v out lab top physical.
 pose(h1:=fun i=>v(h i)). pose(g:=fun i=>h1(f i)).
 pose(advance:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ move top).
 pose(both:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ ext advance).
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(advance _ old)as og;unfold Y in og;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticSelectedStampWitness.ren_comp,!rename_term_comp in og.
 pose proof(advance _ pick0)as pk;rewrite ArithmeticFusedOccurrenceCopyChoice.picked_ren,rename_term_comp in pk.
 assert(ch:derives I(chosen(box(rr g w))(rn g(s 3))(rn h1 fn))).
 { rewrite <-(ArithmeticDevelopedFiringTerminal.picked_ext (rr h1(box v0))(box(rr g w))(rn g(s 3))(rn h1 fn) (rename_term_comp (w 8) h1 f)(rename_term_comp (w 9) h1 f));exact pk. }
 pose proof(advance _ term0)as et;cbn[rename_formula]in et;rewrite rename_term_comp in et.
 pose proof(advance _ bl0)as el;change(derives I(Eq(rn h1 bl)(rn h1(rn f(w 6)))))in el;rewrite rename_term_comp in el.
 pose proof(both _ allow)as granted1;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in granted1.
 pose proof(both _ (and_left _ _ _ pos))as at1;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in at1.
 pose proof(both _ was)as islambda;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in islambda.
 pose proof(both _ table)as tables1;unfold tables in tables1;rewrite ArithmeticLiftedPassProgram.model_ren in tables1.
 assert(step:derives I(seen(rr g pass)(rn g mid)(rn v raw1)(rn v lab1)out lab)).
 { change(derives I(ArithmeticLiftedPassProgram.fact(rn v(rn h(z 25)))(rn v(rn h(z 24)))(rn v(rn h(z 30)))(rn v raw1)(rn v lab1)out lab))in physical.
   rewrite(eq 25),(eq 24),(eq 30),!rename_term_comp in physical;exact physical. }
 pose(agree:=ArithmeticDevelopedPrefixParameters.after_ren(e0 X Z w p s)p pass(s 4)mid f z h v eq).
 pose proof(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ top start)as sb.
 pose proof(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ top stop)as db.
 change(bounds I(obs0(rr v(rr h z)))(rn v(rn h(z 31)))(rn v(rn h(app uf ux)))(rn v(rn h(tag(o 5)bl br))))in sb.
 change(bounds I(obs0(rr v(rr h z)))(rn v(rn h(z 30)))(rn v raw1)(rn v lab1))in db.
 rewrite(ArithmeticDevelopedPrefixParameters.bounds_eq _ _ _ _ _ _ agree),(eq 31),!rename_term_comp,ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in sb.
 rewrite(ArithmeticDevelopedPrefixParameters.bounds_eq _ _ _ _ _ _ agree),(eq 30),!rename_term_comp in db.
 pose proof(top _ prior)as path0;rewrite ArithmeticDevelopedPrefixedSpineFrame.path_ren in path0;unfold pre in path0.
 change(derives I(prefix(obs0(rr v(rr h z)))(key(rn v(rn h(z 31)))(rn v(rn h(app uf ux)))(rn v(rn h(tag(o 5)bl br))))(key(rn v(rn h(z 30)))(rn v raw1)(rn v lab1))))in path0.
 rewrite(ArithmeticDevelopedPrefixParameters.path_eq _ _ _ _ agree),(eq 31),(eq 30),!rename_term_comp,ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in path0.
 pose proof(advance _ prices)as pr;unfold ArithmeticTypedProductGrades.bounds in pr;cbn[rename_formula rename_term]in pr;change(v0 7)with(rn f(w 7))in pr;rewrite !rename_term_comp in pr.
 eapply(ArithmeticDevelopedOffsetSpineBeta.both_parent I(rx g X)(rn g Z)(rp g P)(rr g w)(rn g Q)(rn g U)(rn g D)(rn g V)(rn g T)(rn g oh)(rn g th)
 (rn g(s 0))(rn g(s 1))(rn g(s 2))(rn g(s 3))(rn g(s 4))(rn g(s 5))(rn h1 fn)(rn h1 x)(rn h1 T0)(rr h1 o)(rn h1 uf)(rn h1 bl)(rn h1 ux)(rn h1 br)(rr g p)(rn g mid)(rn v raw1)(rn v lab1)(rr g pass)out lab _
 granted1 at1 og ch islambda et el ltac:(lift both mp ArithmeticUniformStampObservers.models_ren)sb db path0 tables1 step).
 intros K0 h2 F V0 L B ext2 initialF finalF initialX finalX left right real.
 pose(is_product:=and_left _ _ _ product0).
 pose proof(advance _ is_product)as pc;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren in pc.
 pose proof(advance _ cut)as bc;cbn[rename_formula rename_term]in bc;rewrite !rename_term_comp in bc.
 pose(formation:=ArithmeticDevelopedCallerFormation.at_call I(rx g X)(rn g(s 0))(rn g(s 1))(rn h1 fn)(rn h1 x)(rn h1 T0)(rr h1 o)
   (and_left _ _ _ (and_right _ _ _ granted1))og pc).
 pose proof(advance _ arg0)as arg1;unfold Y,v0 in arg1;rewrite operand_ren,ArithmeticSelectedStampWitness.ren_comp,rename_term_comp in arg1.
 assert(arg2:derives I(operand(rx g X)(rn g Z)(rr g w)(rr g s)(rn h1 x)(rn h1(o 0))(rn h1(o 12))(rn h1 ux)(rn h1 br))).
 { unfold operand,ArithmeticOccurrenceCopyDescent.move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,box,rr in arg1|-*;repeat rewrite rename_term_comp in arg1;exact arg1. }
 assert(lex2:derives I(selection(rx g X)(rr g w)(rr g s)(rn h1 fn)(rn h1 x)(rr h1 o))).
 { pose proof(advance _ lex)as a0;unfold selection,ArithmeticSelectedStampStorage.sel in a0|-*;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticBinaryConstructors.binary_rename in a0.
   unfold ArithmeticFusedSelectedApplication.label,ArithmeticRankedRedexProgram.app_stamp in a0|-*;rewrite !ArithmeticCallSyntax.pair_rename in a0.
   change(derives I(ArithmeticSelectedStampProgram.selected(rn h1(rn f(ArithmeticSelectedStampWitness.selections X)))(rn h1(rn f(ArithmeticSelectedStampStorage.size(obs X))))(rn h1(rn f(s 0)))(rn h1(rn f(s 3)))(app(rn h1 fn)(rn h1 x))(ArithmeticFusedSelectedApplication.label(rr h1 o))(rn h1(rn f(w 7)))))in a0.
   repeat rewrite rename_term_comp in a0;exact a0. }
 assert(right2:derives I(right_entry(rx g X)(rn g Z)(rp g P)(rr g w)(rr g s)(rn h1 x)(rr h1 o)(rn h1 ux)(rn h1 br))).
 { assert(small0:derives K(right_entry Y(rn f Z)P1 v0(rr f s)x o ux br))by exact right0.
   pose proof(advance _ small0)as one;unfold Y,P1 in one;rewrite right_entry_ren,ArithmeticSelectedStampWitness.ren_comp,ArithmeticFusedSelectedPathStart.rp_comp,rename_term_comp in one.
   rewrite(right_entry_ext _ _ _ (rr h1 v0)(rr g w) _ _ _ _ _ (fun j=>rename_term_comp(w j)h1 f))in one.
   unfold right_entry,rr,v0 in one|-*;repeat rewrite rename_term_comp in one;exact one. }
 exact(go I g (rn h1 fn)(rn h1 x)(rn h1 T0)(rr h1 o)(rn h1 uf)(rn h1 ux)(rn h1 bl)(rn h1 br)both og ch et el pr formation bc arg2 (and_intro _ _ _ lex2 right2) K0 h2 F V0 L B(rn h2 out)(rn h2 lab)ext2 initialF finalF initialX finalX left right real).
Qed.
Theorem at_selected_prefix G X Z P w Q U D V T oh th p q s n t l u a i j pass mid raw label0 output mark A
 (small:bounded A)(allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (b:bounds G p n t l)(app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))(room:bounds G p mid raw label0)(past:derives G(prefix p(key(s 4)(s 8)(s 9))(key mid raw label0)))
 (table:derives G(tables pass))(edge:derives G(seen pass mid raw label0 output mark))(go:signed_using true G X Z w p s pass mid A):derives G A.
Proof.
 eapply(at_reached_prefix G X Z P w Q U D V T oh th p q s n t l u a i j pass mid raw label0 output mark A small allow hit mp r op b app0 non lam room past table edge).
 intros K f fn x C o uf ux bl br more original chosen et eb prices formed cut arg row0.
 exact(go K f fn x C o uf ux bl br more original chosen et eb prices formed cut arg(and_left _ _ _ row0)).
Qed.
Theorem at_signed_prefix G X Z P w Q U D V T oh th p q s n t l u a i j pass mid raw label0 output mark A
 (small:bounded A)(allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (b:bounds G p n t l)(app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))(room:bounds G p mid raw label0)(past:derives G(prefix p(key(s 4)(s 8)(s 9))(key mid raw label0)))
 (table:derives G(tables pass))(edge:derives G(seen pass mid raw label0 output mark))(go:signed_callback G X Z w p s pass mid A):derives G A.
Proof.
 eapply(at_selected_prefix G X Z P w Q U D V T oh th p q s n t l u a i j pass mid raw label0 output mark A small allow hit mp r op b app0 non lam room past table edge).
 intros K f fn x C o uf ux bl br more original chosen ef eb prices formed cut arg _.
 exact(go K f fn x C o uf ux bl br more original chosen ef eb prices formed cut arg).
Qed.
Theorem at_bounded_prefix G X Z P w Q U D V T oh th p q s n t l u a i j pass mid raw label0 output mark A
 (small:bounded A)(allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (b:bounds G p n t l)(app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))(room:bounds G p mid raw label0)(past:derives G(prefix p(key(s 4)(s 8)(s 9))(key mid raw label0)))
 (table:derives G(tables pass))(edge:derives G(seen pass mid raw label0 output mark))(go:bounded_callback G X w p s pass mid A):derives G A.
Proof.
 eapply(at_signed_prefix G X Z P w Q U D V T oh th p q s n t l u a i j pass mid raw label0 output mark A small allow hit mp r op b app0 non lam room past table edge).
 intros K f fn x C o uf ux bl br ext orig pick et el prices pc bc argument.
 intros J h F V0 L B y a0 more start stop arg_start arg_stop.
 exact(go K f fn x C o uf ux bl br ext orig pick et el prices J h F V0 L B y a0 more start stop).
Qed.
Theorem at_prefix G X Z P w Q U D V T oh th p q s n t l u a i j pass mid raw label0 output mark A
 (small:bounded A)(allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (b:bounds G p n t l)(app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))(room:bounds G p mid raw label0)(past:derives G(prefix p(key(s 4)(s 8)(s 9))(key mid raw label0)))
 (table:derives G(tables pass))(edge:derives G(seen pass mid raw label0 output mark))(go:callback G X w p s pass mid A):derives G A.
Proof.
 eapply(at_bounded_prefix G X Z P w Q U D V T oh th p q s n t l u a i j pass mid raw label0 output mark A small allow hit mp r op b app0 non lam room past table edge).
 intros K f fn x C o uf ux bl br ext orig pick et el prices J h F V0 L B y a0 more start stop left right act.
 exact(go K f fn x C o uf ux bl br ext orig pick et el prices J h F V0 L B y a0 more left right act).
Qed.
End ArithmeticDevelopedFiringAfterOffsets.
Print Assumptions ArithmeticDevelopedFiringAfterOffsets.at_prefix.
Print Assumptions ArithmeticDevelopedFiringAfterOffsets.at_selected_prefix.
Print Assumptions ArithmeticDevelopedFiringAfterOffsets.at_reached_prefix.
