(** Compare the caller's original signed operand with the result of its
    actual annotated copy, using the original lexical selection table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedOccurrenceInduction ArithmeticRankedGradeFunctionality ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticRankStampShiftSupply ArithmeticOffsetGradeRecovery ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftCoherenceSetup
 ArithmeticFusedSymbolicGuardedCopyGrade ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceBinderAction
 ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticSelectedLambdaComparison ArithmeticLambdaGradeDecoration ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopySweepChain
 ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOccurrenceCopyInterface ArithmeticOccurrenceRouteAlternatives
 ArithmeticFusedOccurrenceCopyReductive ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTransport
 ArithmeticFusedOccurrenceCopySweep ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceChecks ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedPathStart
 ArithmeticOffsetSubstitutionSetup ArithmeticRankStampWitness ArithmeticHereditaryNormalSetup ArithmeticSelectedStampStorage
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedSelectedOperandIdentity ArithmeticFusedOccurrenceCopyInterfaceUse
 ArithmeticOccurrenceCopyCarrier ArithmeticDevelopedRootOperand ArithmeticFusedSelectedApplication ArithmeticSourceModelWitnesses ArithmeticFusedSelectedTypedMarkWitness ArithmeticArgumentPruning ArithmeticUniformContractumSupply ArithmeticUniformSweepBeta ArithmeticFusedOccurrenceCopyRoot.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandStamp ArithmeticTypingRowDescent ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSelectedTypedMark ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticTypedEnvironmentSyntax ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer ArithmeticRankedLookupInterfaces ArithmeticDevelopedClassifierNormal ArithmeticTypedSourceProductTyping ArithmeticFusedCompactVariableOrigin ArithmeticDevelopedCopiedOperandPrices.
Module ArithmeticDevelopedRegisteredOperandCopy.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.ProjectGet.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation rk:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation sh:=ArithmeticOccurrenceBinderAction.raised.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. 
Local Abbreviation scope p n x:=(ArithmeticCheckerFacts.fact (p 3)(Succ(p 1)) Scope [n;x]).
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. 
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation side:=ArithmeticFusedOccurrenceCopySweepCode.side.

Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation select:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation sm:=ArithmeticSelectedStampProgram.model.
Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Ltac carry m h law := ea_transport m h law.

Record inputs G (p cb:fs) S Z W R B T d n x l g h:=Inputs {
 price_model:derives G(model p); replacement:derives G(ent p d n x l g h);
 scope_model:derives G(raw B T(Succ B)); scoped:derives G(ArithmeticCheckerFacts.fact T(Succ B)Scope[n;x]);
 syntax:derives G(raw W R(Succ W)); guards:derives G(sm S R(Succ W)Z); copies:derives G(cm cb) }.
Arguments Inputs {G p cb S Z W R B T d n x l g h}.
Arguments price_model {G p cb S Z W R B T d n x l g h}.
Arguments replacement {G p cb S Z W R B T d n x l g h}.
Arguments scope_model {G p cb S Z W R B T d n x l g h}.
Arguments scoped {G p cb S Z W R B T d n x l g h}.
Arguments syntax {G p cb S Z W R B T d n x l g h}.
Arguments guards {G p cb S Z W R B T d n x l g h}.
Arguments copies {G p cb S Z W R B T d n x l g h}.
Definition later G p cb S Z W R B T d n x l g h (iv:inputs G p cb S Z W R B T d n x l g h)
 J f(m:ArithmeticSourceModelWitnesses.extends G J f):inputs J(ren f p)(ren f cb)(rn f S)(rn f Z)(rn f W)(rn f R)(rn f B)(rn f T)(rn f d)(rn f n)(rn f x)(rn f l)(rn f g)(rn f h).
Proof.
 destruct iv as [mp arg mb sc mr ms cp];constructor.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ m mp).
 - pose proof(m _ arg)as a;unfold ent in a;rewrite ArithmeticRankedRedexProgram.fact_rename in a;exact a.
 - carry m mb ArithmeticCheckerFacts.model_rename.
 - carry m sc ArithmeticCheckerFacts.fact_rename.
 - carry m mr ArithmeticCheckerFacts.model_rename.
 - carry m ms ArithmeticSelectedStampProgram.model_rename.
 - carry m cp ArithmeticOccurrenceCopyDescent.models_ren.
Defined.
Lemma body G p box S Z W R B T d n x l g h orig q shifted cap m t b i flag e N u a j hf k depth
 (iv:inputs G p box S Z W R B T d n x l g h)(O:derives G(model orig))(Q:derives G(model q))(lift:derives G(sh box x shifted))
 (old:derives G(ent orig cap m t b i flag))(new:derives G(ent q e N u a j hf))
 (copied:derives G(move box k shifted l t b u a))(selected:derives G(select Z S depth k t b g)):derives G(Eq i j).
Proof.
 eapply(ArithmeticRankStampShiftSupply.fresh G(p 0)(p 1)(p 2)(p 3)B T(box 0)(box 1)d n x l g h Zero shifted _
 (price_model iv)(replacement iv)(scope_model iv)(and_left _ _ _ (copies iv))(zero _ _)(scoped iv)lift).
 intros J f A U Z1 more rm rank0 scope0 arg0.
 pose(iv1:=later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iv _ _ more).
 pose proof(more _ old)as oo;unfold ent in oo;rewrite ArithmeticRankedRedexProgram.fact_rename in oo.
 pose proof(more _ new)as nn;unfold ent in nn;rewrite ArithmeticRankedRedexProgram.fact_rename in nn.
 exact(ArithmeticFusedSymbolicGuardedCopyGrade.copy J(ren f orig)(rn f cap)(rn f m)(rn f t)(rn f b)(rn f i)(rn f flag)
 (ArithmeticOffsetGradeRecovery.table(ArithmeticRankStampShiftSupply.size(rn f(p 0))A)Z1 U(Succ A))(rn f d)(Succ(rn f n))(rn f shifted)(rn f l)(rn f g)(rn f h)
 (ren f q)(rn f e)(rn f N)(rn f u)(rn f a)(rn f j)(rn f hf)(ren f box)(rn f k)(rn f S)(rn f Z)(rn f W)(rn f R)(rn f depth)
 (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more O)oo rank0 arg0(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more Q)nn
 (copies iv1)ltac:(carry more copied ArithmeticOccurrenceCopyDescent.move_ren)(syntax iv1)(guards iv1)ltac:(carry more selected ArithmeticSelectedStampProgram.selected_rename)).
Qed.
Lemma from_entry G old_table p q box S Z W R BB TT cap d n x l g h N A t cv i j al bl bh k depth m u a I J s offset
 (model0:derives G(model old_table))(iv:inputs G p box S Z W R BB TT d n x l g h)(Q:derives G(models q))
 (original:derives G(ent old_table cap N t bl j bh))
 (action:derives G(move box k x l (lam A t)(bind cv i al bl)u a))
 (selected:derives G(select Z S depth k (lam A t)(bind cv i al bl) g))
 (record:derives G(side (rk q)(q 4)m u a I J s offset)):derives G(And(Eq i I)(Eq j J)).
Proof.
 pose (child:=and_right _ _ _ (ArithmeticSelectedStampViews.binder G S Z W R depth k A t al bl cv i g true (guards iv) selected)).
 eapply (ArithmeticOccurrenceBinderAction.children G box k x l A t al bl cv i u a);[exact(copies iv)|exact action|].
 intros K f B v ll rr y mv raw stamp copies.
 pose proof (mv _ record) as data;rewrite ArithmeticFusedOccurrenceCopySweepChain.side_ren in data.
 pose(iv1:=later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iv _ _ mv).
 pose proof (mv _ Q) as qq;rewrite ArithmeticUniformStampObservers.models_ren in qq.
 pose proof (mv _ child) as xx;rewrite ArithmeticSelectedStampProgram.selected_rename in xx.
 pose proof (mv _ original) as oo;unfold ent in oo;rewrite ArithmeticRankedRedexProgram.fact_rename in oo.
 pose (terms:=transitivity _ _ _ _ (symmetry _ _ _ raw)(and_left _ _ _ data)).
 pose (marks:=transitivity _ _ _ _ (symmetry _ _ _ stamp)(and_left _ _ _ (and_right _ _ _ data))).
 pose (dom:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ marks)).
 pose (eb:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ terms).
 pose (el:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ marks)).
 pose (actual:=and_right _ _ _ (and_right _ _ _ copies)).
 assert (cp:derives K(move (ren f box)(Succ(rn f k))y(rn f l)(rn f t)(rn f bl)((ren f s)(1+offset))((ren f s)(4+offset)))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact actual]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact actual]];repeat first[split|exact tt|apply eq_reflexivity|exact eb|exact el]. }
 cbn [rename_formula];apply and_intro;[exact dom|].
 eapply (body K (ren f p)(ren f box)(rn f S)(rn f Z)(rn f W)(rn f R)(rn f BB)(rn f TT)(rn f d)(rn f n)(rn f x)(rn f l)(rn f g)(rn f h)(ren f old_table)(pars(ren f q))y
 (rn f cap) (rn f N)(rn f t)(rn f bl)(rn f j)(rn f bh)((ren f s)(5+offset))(Succ(rn f m))((ren f s)(1+offset))((ren f s)(4+offset))(rn f J)((ren f s)(6+offset))(Succ(rn f k))(Succ(rn f depth)));
 [exact iv1|exact (ArithmeticRankedOccurrenceInduction.lift_model G old_table K f mv model0)|get qq|get copies|exact oo|get data|exact cp|exact xx].
Qed.

Lemma after_sweep G orig p q cb S Z W R B T d n x l g h cap N ann t total i j al bl bh k depth m u a output mark
 (iv:inputs G p cb S Z W R B T d n x l g h)(old_table:derives G(model orig))(qc:derives G(models q))
 (body0:derives G(ent orig cap N t bl j bh))(cp:derives G(move cb k x l(lam ann t)(bind total i al bl)u a))
 (choice:derives G(select Z S depth k(lam ann t)(bind total i al bl)g))
 (sweep:derives G(ArithmeticFusedOccurrenceCopySweepCode.keeps q m u a output mark)):
 derives G(rd(pars q)m output mark i j).
Proof.
 pose(head:=ArithmeticFusedOccurrenceCopyReductive.binder _ _ _ _ _ _ _ _ _ _ _ _ _ (copies iv)cp).
 pose(track:=imp_elim _ _ _ sweep head).
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopySweepCode.language G true
  (ArithmeticFusedOccurrenceCopySweepCode.options q)u a m output mark);[exact track|].
 intros K f s ext bounds seen;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose proof(ext _ cp)as act;rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticBinaryConstructors.binary_rename in act.
 unfold bind in act;rewrite !ArithmeticCallSyntax.pair_rename in act.
 pose proof(ext _ choice)as allowed;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticBinaryConstructors.binary_rename in allowed.
 unfold bind in allowed;rewrite !ArithmeticCallSyntax.pair_rename in allowed.
 pose proof(ext _ body0)as b0;unfold ent in b0;rewrite ArithmeticRankedRedexProgram.fact_rename in b0.
 pose(q1:=ren f q);pose(iv1:=later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iv _ _ ext).
 pose(pair:=from_entry K(ren f orig)(ren f p)q1(ren f cb)(rn f S)(rn f Z)(rn f W)(rn f R)(rn f B)(rn f T)(rn f cap)(rn f d)
 (rn f n)(rn f x)(rn f l)(rn f g)(rn f h)(rn f N)(rn f ann)(rn f t)(rn f total)(rn f i)(rn f j)(rn f al)(rn f bl)(rn f bh)
 (rn f k)(rn f depth)(rn f m)(rn f u)(rn f a)(s 0)(s 1)s 2(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext old_table)iv1
 ltac:(carry ext qc ArithmeticUniformStampObservers.models_ren)b0 act allowed(and_left _ _ _ seen)).
 eapply(ArithmeticFusedOccurrenceCopyInterface.pack K(pars q1)_ _ _ _ _ s 9);[intros a0 lt0;apply bounds;cbn;lia|].
 eapply ArithmeticFusedOccurrenceCopyInterface.change;[apply symmetry;exact(and_left _ _ _ pair)|apply symmetry;exact(and_right _ _ _ pair)|exact(and_right _ _ _ seen)].
Qed.

Theorem through G orig p q cb S Z W R B T d n x l g h N t b i j k depth m u a output mark
 (iv:inputs G p cb S Z W R B T d n x l g h)(old_table:derives G(model orig))(qc:derives G(models q))
 (old:derives G(rd orig N t b i j))(cp:derives G(move cb k x l t b u a))(choice:derives G(select Z S depth k t b g))
 (sweep:derives G(ArithmeticFusedOccurrenceCopySweepCode.keeps q m u a output mark)):
 derives G(rd(pars q)m output mark i j).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true orig t b N i j);[exact old|].
 intros K f v more _ record;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose(term0:=and_left _ _ _ record);pose(label0:=and_left _ _ _ (and_right _ _ _ record)).
 pose proof(more _ cp)as ax;rewrite ArithmeticOccurrenceCopyDescent.move_ren in ax.
 pose proof(more _ choice)as sel0;rewrite ArithmeticSelectedStampProgram.selected_rename in sel0.
 eapply(after_sweep K(ren f orig)(ren f p)(ren f q)(ren f cb)(rn f S)(rn f Z)(rn f W)(rn f R)(rn f B)(rn f T)(rn f d)
 (rn f n)(rn f x)(rn f l)(rn f g)(rn f h)(v 5)(Succ(rn f N))(v 0)(v 1)(v 2)(rn f i)(rn f j)(v 3)(v 4)(v 6)
 (rn f k)(rn f depth)(rn f m)(rn f u)(rn f a)(rn f output)(rn f mark)(later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iv _ _ more)
 (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more old_table)ltac:(carry more qc ArithmeticUniformStampObservers.models_ren)).
 - exact(and_right _ _ _ (and_right _ _ _ record)).
 - apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ ax)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ ax)]];
   repeat first[split|apply eq_reflexivity|exact term0|exact label0|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact sel0];repeat first[split|apply eq_reflexivity|exact term0|exact label0|exact tt].
 - carry more sweep ArithmeticFusedOccurrenceCopySweepCode.keeps_ren.
Qed.

Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation box_of:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation selections:=ArithmeticSelectedStampWitness.selections.
Local Abbreviation sb:=ArithmeticHereditaryNormalSetup.syntax_bound.
Local Abbreviation st:=ArithmeticHereditaryNormalSetup.syntax_table.
Local Abbreviation bound:=ArithmeticOffsetSubstitutionSetup.source_bound.
Local Abbreviation syntax_of:=ArithmeticOffsetSubstitutionSetup.source_table.
Local Abbreviation charts:=ArithmeticDevelopedSourceChecks.models.
Local Abbreviation sg:=ArithmeticSelectedStampStorage.size.
Local Abbreviation app:=(binary TApp).
Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation paid:=ArithmeticFusedSelectedPathStart.funded.

Definition at_grant G X Z P w Q U D V T oh th (authorization:derives G(grant X Z P w Q U D V T oh th)):
 inputs G(src X)(box_of w)(sg(obs X))(selections X)(sb(obs X))(st(obs X))(bound P)(syntax_of P)Zero(w 3)(w 5)(w 6)(w 7)oh.
Proof.
 assert(cfg:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))by get authorization.
 assert(machines:derives G(charts X w))by get authorization.
 assert(funding:derives G(paid X P w))by get authorization.
 assert(signed:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by get authorization.
 constructor.
 - exact(and_left _ _ _ machines).
 - exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ signed)))).
 - exact(ArithmeticOffsetSubstitutionSetup.source_model _ _ (and_left _ _ _ funding)).
 - get funding.
 - exact(ArithmeticHereditaryNormalSetup.original_model _ _ cfg).
 - get machines.
 - get machines.
Defined.

Theorem at_caller G X Z P0 w Q U D V T oh th fn x o E p s r d old F R P source_n i j
 (authorization:derives G(grant X Z P0 w Q U D V T oh th))
 (guard0:derives G(ArithmeticSelectedStampStorage.sel(obs X)(selections X)(w 0)(w 4)(app fn x)(label o)(w 7)))
 (original:derives G(ArithmeticDevelopedRootOperand.input X w E x(o 0)(o 12)(s 3)(s 5)))
 (signed:derives G(rd(src X)source_n x(o 12)i j))
 (children:derives G(ArithmeticUniformSweepProvenance.call(ArithmeticFusedOccurrenceCopyPolicy.observed R P)p d old s r))
 (fr:ArithmeticUniformSweepBetaSource.frame G p old s d r F):
 derives G(rd(pars p)(s 1)(r 6)(r 7)i j).
Proof.
 pose(iv:=at_grant _ _ _ _ _ _ _ _ _ _ _ _ authorization).
 pose(sel0:=ArithmeticSelectedStampViews.application G(sg(obs X))(selections X)(sb(obs X))(st(obs X))(w 0)(w 4)fn x(o 10)(o 12)(o 5)(w 7)(guards iv)guard0).
 eapply(through G(src X)(src X)p(box_of w)(sg(obs X))(selections X)(sb(obs X))(st(obs X))(bound P0)(syntax_of P0)Zero(w 3)(w 5)(w 6)(w 7)oh
 source_n x(o 12)i j(w 4)(w 0)(s 1)(s 3)(s 5)(r 6)(r 7)iv(price_model iv)
 (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr)signed(and_right _ _ _ original)(and_right _ _ _ sel0)).
 exact(and_right _ _ _ (ArithmeticFusedOccurrenceCopySweep.inputs G _ p d old s r children)).
Qed.
(** A beta whose body selects its argument returns that argument's actual
    decoration. If the registered source argument was a lambda, its original
    domain read pays both grades at the resulting classifier. *)
Theorem selected_lambda G X Z P0 w U0 U1 D0 V0 T0 oh th fn x o E p s r d old F R P
 K F0 ST SR budget v ctrl tick k D u C cod ca0 av cb0 bv tr hc ha ann body raw0 script L H Y ca i cb j
 K0 z A B returned V ac ai bc bi xx hh yy ss copy label0 flag lamA lamB
 (Q:=obs X)(M:=ArithmeticFusedSymbolicOffsetRoot.target F0 ST SR)
 (authorization:derives G(grant X Z P0 w U0 U1 D0 V0 T0 oh th))
 (resources:ArithmeticFusedPathDeclarationProductRanks.resources G Q K M F0 ST SR budget v ctrl)
 (stamp:derives G(ArithmeticFusedOperandStamp.row Q K M F0 v ctrl tick))
 (fit:derives G(Le tick(ArithmeticTypingRowDescent.carrier Q)))
 (geo:derives G(ArithmeticFusedOperandScene.scene Q F0 v ctrl(s 1)k E D u))
 (mix:derives G(ArithmeticFusedPathDeclarationApplicationSource.mixture Q M tick(Succ(s 1))E fn x C(o 0)cod ca0 av cb0 bv tr hc ha))
 (depth:derives G(Eq(w 0)(Succ(s 1))))
 (guard0:derives G(ArithmeticSelectedStampStorage.sel Q(selections X)(w 0)(w 4)(app fn x)(label o)(w 7)))
 (original:derives G(ArithmeticDevelopedRootOperand.input X w E x(o 0)(o 12)(s 3)(s 5)))
 (registration:derives G(ArithmeticFusedSelectedTypedMark.row X Z(Succ(s 1))E x(o 0)(o 12)))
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
 pose(identity:=ArithmeticDevelopedSelectedOperandIdentity.at_firing G p s r d old F copy label0 flag lamA lamB K0(s 1)D z A B returned V ac ai bc bi xx hh yy ss checked fr contract selected fired entry result).
 pose(type_id:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ identity))).
 pose(domain_type:=transitivity _ _ _ _ (symmetry _ _ _ type_id)product).
 pose(rules:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready resources)).
 pose(fnty:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ mix))).
 pose(normal:=ArithmeticDevelopedClassifierNormal.fixed _ _ _ _ _ _ _ _ rules(ArithmeticFusedPathDeclarationProductRanks.normal resources)
 (ArithmeticFusedPathDeclarationProductRanks.qsize resources)(ArithmeticFusedPathDeclarationProductRanks.paid resources)fnty).
 pose(dom_nf:=and_left _ _ _ (ArithmeticTypedSourceProductTyping.normal_children G M(Succ(s 1))(o 0)cod(ArithmeticFusedPathDeclarationProductRanks.normal resources)normal)).
 assert(source_typed:derives G(ArithmeticFusedCompactVariableOrigin.typed Q(Succ(s 1))E x(o 0))).
 { pose(old_typed:=and_left _ _ _ original);apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ old_typed)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ old_typed)]];repeat first[split|apply eq_reflexivity|exact depth|exact tt]. }
 assert(observed_domain:derives G(ArithmeticCapturedBinderRows.row K(s 1)k u(o 0)raw0 script(binary TPi L H))).
 { apply and_intro;[exact(and_left _ _ _ domain)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ domain)]];
   repeat first[split|apply eq_reflexivity|exact domain_type|exact tt]. }
 pose(source_read:=ArithmeticDevelopedCopiedOperandPrices.at_operand G X Z K F0 ST SR budget v ctrl tick(s 1)k E D u x(o 12)(o 0)ca0 ann body raw0 script L H Y ca i cb j
 resources stamp fit geo(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ mix)))dom_nf registration
 ltac:(get authorization)source_typed source_head observed_domain model_y prices).
 pose(copied:=at_caller G X Z P0 w U0 U1 D0 V0 T0 oh th fn x o E p s r d old F R P(Succ(s 1))i j authorization guard0 original source_read children fr).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.point G(pars p)(s 1)(r 6)(r 7)(r 9)label0 i j (and_left _ _ _ identity)(and_left _ _ _ (and_right _ _ _ identity))copied).
Qed.
End ArithmeticDevelopedRegisteredOperandCopy.
Print Assumptions ArithmeticDevelopedRegisteredOperandCopy.at_caller.
Print Assumptions ArithmeticDevelopedRegisteredOperandCopy.through.
Print Assumptions ArithmeticDevelopedRegisteredOperandCopy.selected_lambda.
