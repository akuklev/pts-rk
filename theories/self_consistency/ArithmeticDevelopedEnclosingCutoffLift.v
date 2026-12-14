(** Replay the right child and transport a selected lambda reading across the recorded binder lift. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import
 StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticScopeViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction
 ArithmeticRankStampShiftSupply ArithmeticOffsetShiftProgram ArithmeticOffsetGradeRecovery
 ArithmeticOffsetSubstitutionSetup ArithmeticDomainSyntax ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopySweepChain
 ArithmeticOccurrenceRouteAlternatives ArithmeticSourceModelWitnesses
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDevelopedEnclosingSweptRank
 ArithmeticDevelopedEnclosingBodyOrigin ArithmeticFusedOccurrenceCopyChoice
 ArithmeticDevelopedSelectedBetaQueries ArithmeticSelectedStampWitness ArithmeticUniformSweepBetaSource
 ArithmeticDevelopedTerminalOffset ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticOccurrenceCopyCarrier
 ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticSourceStageSelection ArithmeticInductionSyntax
 ArithmeticUniformSweepWitness ArithmeticUniformSweepInduction ArithmeticUniformSweepSite
 ArithmeticLiftedPassStorage ArithmeticLiftedPassProgram ArithmeticLiftedPassCases
 ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality ArithmeticLiftedPassAgreementEffects
 ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopySweep
 ArithmeticParallelPassObservation ArithmeticUniformRankedNodes ArithmeticDevelopedRegisteredChildren
 ArithmeticFusedSelectedQueryPolicy ArithmeticHereditaryNormalSetup ArithmeticShiftNodeView
 ArithmeticShiftOutputScope ArithmeticModelCarrier ArithmeticOriginalModelExistence
 ArithmeticDevelopedEnclosingCalleeEdge ArithmeticUniformSweep ArithmeticDevelopedPhysicalSourceQueries
 ArithmeticDevelopedPhysicalQueryMotive ArithmeticFusedSelectedOffsetReading.

Module ArithmeticDevelopedEnclosingCutoffLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation rm:=ArithmeticCheckerFacts.model.
 Local Abbreviation shifted:=ArithmeticOffsetShiftProgram.fact. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation lam:=(binary TLam).
Local Abbreviation size:=ArithmeticRankStampShiftSupply.size. Local Abbreviation table0:=ArithmeticOffsetGradeRecovery.table. Local Abbreviation side:=ArithmeticFusedOccurrenceCopySweepCode.side.
Local Abbreviation lang:=ArithmeticFusedOccurrenceCopyInterface.language.
Local Abbreviation table:=ArithmeticFusedSelectedOffsetReading.table.
Local Abbreviation changed:=ArithmeticFusedSelectedOffsetReading.changed.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation size_bounds:=ArithmeticFusedSelectedOffsetReading.size_bounds.
Local Ltac lift H m rule:=let a:=fresh in pose proof (m _ H)as a;rewrite rule in a;exact a.
Local Lemma node G w W R Z n t l i j k u A b (s:fs)
 (M:derives G(model w))(N:derives G(model(table(w 0)W R Z)))(raw0:derives G(rm W R(Succ W)))
 (bounds:forall h,h<7->derives G(Le(s h)(w 0)))(old:derives G(side(w 0)(w 1)n t l i j s 0))
 (sh:derives G(raw R(Succ W)Shift[Succ k;s 1;b]))(sc:derives G(raw R(Succ W)Scope[Succ n;u]))(eq:derives G(Eq u(lam A b))):
 derives G(read(table(w 0)W R Z)(Succ n)u l i j).
Proof.
 assert(sf:derives G(raw R(Succ W)Scope[Succ n;lam A b])) by
 (eapply ArithmeticFactTransport.transport;[|exact sc];repeat first[split|exact tt|apply eq_reflexivity|exact eq]).
 pose (children:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode W R (Succ n) A b raw0 sf).
 pose (bod:=ArithmeticRankStampShiftSupply.supplied G (w 0)(w 1)(w 2)(w 3)W R Z(s 5)(Succ n)(s 1)(s 4)j(s 6)(Succ k)b M (and_right _ _ _ (and_right _ _ _ old)) raw0 N sh(and_right _ _ _ children)).
 pose (room:=size_bounds G(w 0)W).
 eapply(ArithmeticFusedOccurrenceCopyInterface.pack G(table(w 0)W R Z)(Succ n)u l i j (changed s A b)0).
 - intros h H;rewrite Nat.add_0_r;destruct h as [|[|h]].
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ Scope [Succ n;A]1(and_left _ _ _ children))|eapply and_right;exact room].
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ Scope [Succ(Succ n);b]1(and_right _ _ _ children))|eapply and_right;exact room].
   + eapply transitive;[apply bounds;exact H|eapply and_left;exact room].
 - apply and_intro;[exact eq|apply and_intro;[eapply and_left;eapply and_right;exact old|exact bod]].
Qed.
Local Lemma at_side G w W R Z n t l i j k u (s:fs)
 (M:derives G(model w))(N:derives G(model(table(w 0)W R Z)))(raw0:derives G(rm W R(Succ W)))
 (bounds:forall h,h<7->derives G(Le(s h)(w 0)))(old:derives G(side(w 0)(w 1)n t l i j s 0))
 (sh:derives G(raw R(Succ W)Shift[k;t;u]))(sc:derives G(raw R(Succ W)Scope[Succ n;u])):
 derives G(read(table(w 0)W R Z)(Succ n)u l i j).
Proof.
 assert (rawlam:derives G(raw R(Succ W)Shift[k;lam(s 0)(s 1);u])) by
 (eapply ArithmeticFactTransport.transport;[|exact sh];repeat first[split|exact tt|apply eq_reflexivity|eapply and_left;exact old]).
 pose (view:=ArithmeticShiftNodeView.node_view G ArithmeticBinaryConstructors.LamNode W R k(s 0)(s 1)u raw0 rawlam).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 match goal with |-derives (?head::?K) _=>pose (f:=fun i=>2+i);pose (mv:=ArithmeticSourceModelWitnesses.under_block 2 G W head);pose (node0:=here K head)end.
 pose proof (mv _ N)as nn;unfold model,table,table0 in nn;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticRankStampShiftSupply.size_rename in nn.
 assert (E:forall h,rn f(table(w 0)W R Z h)=table(rn f(w 0))(rn f W)(rn f R)(rn f Z)h) by (intros [|[|[|h]]];first[apply ArithmeticRankStampShiftSupply.size_rename|reflexivity]).
 rewrite(ArithmeticFusedOccurrenceCopyInterface.reading_ext (rr f(table(w 0)W R Z))(table(rn f(w 0))(rn f W)(rn f R)(rn f Z)) _ _ _ _ _ E).
 eapply(node _ (rr f w)(rn f W)(rn f R)(rn f Z)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)(rn f k)(rn f u)(Var 1)(Var 0)(rr f s)).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model G w _ f mv M).
 - exact nn.
 - lift raw0 mv ArithmeticCheckerFacts.model_rename.
 - intros h H;exact(mv _ (bounds h H)).
 - lift old mv ArithmeticFusedOccurrenceCopySweepChain.side_ren.
 - do 2 eapply and_right;exact node0.
 - lift sc mv ArithmeticCheckerFacts.fact_rename.
 - eapply and_left;exact node0.
Qed.
Theorem at_raw_shift G w W R Z n t l i j k u
 (M:derives G(model w))(N:derives G(model(table(w 0)W R Z)))(raw0:derives G(rm W R(Succ W)))
 (old:derives G(read w n t l i j))(sh:derives G(raw R(Succ W)Shift[k;t;u]))(sc:derives G(raw R(Succ W)Scope[Succ n;u])):
 derives G(read(table(w 0)W R Z)(Succ n)u l i j).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch lang G true w t l n i j);[exact old|].
 intros J f s mv bounds row;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 assert (E:forall h,rn f(table(w 0)W R Z h)=table(rn f(w 0))(rn f W)(rn f R)(rn f Z)h) by (intros [|[|[|h]]];first[apply ArithmeticRankStampShiftSupply.size_rename|reflexivity]).
 rewrite(ArithmeticFusedOccurrenceCopyInterface.reading_ext (rr f(table(w 0)W R Z))(table(rn f(w 0))(rn f W)(rn f R)(rn f Z)) _ _ _ _ _ E).
 eapply(at_side J(rr f w)(rn f W)(rn f R)(rn f Z)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)(rn f k)(rn f u)s).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model G w _ f mv M).
 - pose proof(mv _ N)as nn;unfold model,table,table0 in nn;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticRankStampShiftSupply.size_rename in nn;exact nn.
 - lift raw0 mv ArithmeticCheckerFacts.model_rename.
 - exact bounds.
 - exact row.
 - lift sh mv ArithmeticCheckerFacts.fact_rename.
 - lift sc mv ArithmeticCheckerFacts.fact_rename.
Qed.

Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation base:=ArithmeticRankStampShiftSupply.base.
Local Abbreviation raw_model:=ArithmeticCheckerFacts.model.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].

(** Extend the two independent raw observers before constructing the target
    rank table. The lift and its output scope then live in the same table. *)
Local Lemma supply G w B T W R n x l i j u goal
 (old:derives G(model w))(source:derives G(read w n x l i j))
 (syntax:derives G(raw_model B T(Succ B)))(sc:derives G(raw T(Succ B)Scope[n;x]))
 (machine:derives G(raw_model W R(Succ W)))(raised:derives G(raw R(Succ W)Shift[Zero;x;u]))
 (use:forall K f S,ext G K f->derives K(model S)->
   derives K(read S(Succ(rn f n))(rn f u)(rn f l)(rn f i)(rn f j))->derives K(rename_formula f goal)):
 derives G goal.
Proof.
 pose(A:=base B W).
 eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G A(Succ A))|].
 match goal with |- derives (?hd::?L) _ => pose(m:=ArithmeticSourceModelWitnesses.under_binder G hd);pose(big:=and_right _ _ _ (here L hd));pose(J:=hd::L) end.
 pose(f:=Datatypes.S).
 assert(sh:derives J(raw(Var 0)(Succ(rn f A))Shift[Zero;rn f x;rn f u])).
 { eapply(ArithmeticModelCarrier.original_fact J(rn f W)(rn f A)(rn f R)(Var 0));[unfold A;rewrite ArithmeticRankStampShiftSupply.base_rename;apply ArithmeticDigitBounds.extend_left|
   lift machine m ArithmeticCheckerFacts.model_rename|exact big|lift raised m ArithmeticCheckerFacts.fact_rename]. }
 assert(scope1:derives J(raw(Var 0)(Succ(rn f A))Scope[Succ(rn f n);rn f u])).
 { eapply(ArithmeticShiftOutputScope.output_scope J(rn f B)(rn f T)(rn f A)(Var 0)(rn f n)Zero(rn f x)(rn f u));[lift syntax m ArithmeticCheckerFacts.model_rename|exact big|
  unfold A;rewrite ArithmeticRankStampShiftSupply.base_rename;apply ArithmeticAdditionCancellation.extend_right|apply zero|lift sc m ArithmeticCheckerFacts.fact_rename|exact sh]. }
 pose(V:=size(rn f(w 0))(rn f A)).
 eapply ex_elim;[exact(ArithmeticRankedRedexProgram.exists_model J V(Var 0)(Succ(rn f A)))|].
 match goal with |-derives (?hd::?L) _=>pose(m1:=ArithmeticSourceModelWitnesses.under_binder J hd);pose proof(and_right _ _ _ (here L hd))as tab;pose(K:=hd::L) end.
 pose(h:=fun k=>f(f k)).
 pose(m2:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m m1).
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(S:=table(rn h(w 0))(rn f(rn f A))(Var 1)(Var 0)).
 assert(ms:derives K(model S)).
 { change (derives K(ArithmeticRankedRedexProgram.model(shift_term V)(Var 1)(Succ(rn f(rn f A)))(Var 0))) in tab;unfold shift_term,V in tab;rewrite ArithmeticRankStampShiftSupply.size_rename in tab;replace (rn Datatypes.S(rn f(w 0))) with (rn h(w 0)) in tab by (unfold h,f;rewrite rename_term_comp;reflexivity);exact tab. }
 apply(use K h S m2 ms).
 eapply(at_raw_shift K(rr h w)(rn f(rn f A))(Var 1)(Var 0)(rn h n)(rn h x)(rn h l)(rn h i)(rn h j)Zero(rn h u)).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ m2 old).
 - exact ms.
 - lift big m1 ArithmeticCheckerFacts.model_rename.
 - lift source m2 ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 - change(derives K(raw(Var 1)(Succ(rn f(rn f A)))Shift[Zero;rn h x;rn h u]));replace (rn h x) with (rn f(rn f x)) by (rewrite rename_term_comp;reflexivity);replace (rn h u) with (rn f(rn f u)) by (rewrite rename_term_comp;reflexivity);lift sh m1 ArithmeticCheckerFacts.fact_rename.
 - replace (rn h n) with (rn f(rn f n)) by (rewrite rename_term_comp;reflexivity);replace (rn h u) with (rn f(rn f u)) by (rewrite rename_term_comp;reflexivity);lift scope1 m1 ArithmeticCheckerFacts.fact_rename.
Qed.

Local Definition compare (p q:fs) i:=match i with
 |0=>p 0|1=>p 1|2=>p 2|3=>p 3|4=>p 4|5=>p 5|S(S(S(S(S(S j)))))=>q j end.

Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation mon:=ArithmeticDevelopedPhysicalQueryMotive.monitor.
Local Abbreviation request:=ArithmeticDevelopedPhysicalQueryMotive.request.
Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps.
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields. Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation bet:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation parts:=ArithmeticLiftedPassCases.observations.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation edge:=ArithmeticUniformSweepWitness.edge.
 Local Abbreviation output:=ArithmeticUniformSweepWitness.output.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation fixed:=ArithmeticUniformSweepInduction.fixed. Local Abbreviation family:=ArithmeticUniformSweepInduction.pass.
Local Abbreviation motive:=ArithmeticUniformSweepInduction.motive. Local Abbreviation rank:=ArithmeticRankedRedexCases.entry.
Local Abbreviation prefix A e t:=(ArithmeticInductionSyntax.before(ArithmeticRankedOccurrenceInduction.property(motive A)e)t).
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Lemma grid_field p f i:rr f(grid p)i=grid(rr f p)i.
Proof. destruct i as [|[|[|[|[|i]]]]];[exact(ArithmeticLiftedPassStorage.size_ren p(p 11)f)|reflexivity|reflexivity|reflexivity|reflexivity|exact(ArithmeticLiftedPassStorage.bound_ren p(p 11)f)]. Qed.
Local Lemma valid_ext p q (E:forall i,p i=q i):valid p=valid q.
Proof. unfold valid,ArithmeticLiftedPassConstructors.tables;repeat rewrite E;reflexivity. Qed.

Local Lemma edge_mark G A p n t l g h y a b flag
 (label:derives G(Eq a b))(old:derives G(edge A p n t l g h y a flag)):
 derives G(edge A p n t l g h y b flag).
Proof.
 pose(F:=edge A(rr Datatypes.S p)(shift_term n)(shift_term t)(shift_term l)(shift_term g)(shift_term h)(shift_term y)(Var 0)(shift_term flag)).
 assert(conv:forall z,inst z F=edge A p n t l g h y z flag).
 { intro z;unfold inst,F;rewrite ArithmeticUniformSweepWitness.edge_sub,!instantiate_shift_term.
   apply ArithmeticUniformSweepWitness.edge_ext;intro k;apply instantiate_shift_term. }
 rewrite <-(conv b);eapply eq_subst;[exact label|rewrite conv;exact old].
Qed.

Local Lemma observed_right G Q Pol X Z P w K Y addr D depth k arg p b d n t l g h u a
 (A:=mon(clocked Q Pol)X Z P w K Y addr D depth k arg)
 (own:derives G(valid(grid p)))(other:derives G(valid b))(actual:derives G(seen b n t l u a))
 (run:derives G(output A p d n t l g h u)):
 derives G(And(request X Z P w K Y addr D depth k arg p n t l u a)(keeps p n t l u a)).
Proof.
 eapply ArithmeticUniformSweepWitness.open_output;[exact run|];intros J f z flag more node.
 cbn[rename_formula];rewrite ArithmeticDevelopedPhysicalQueryMotive.request_ren,ArithmeticFusedOccurrenceCopySweepCode.keeps_ren.
 pose(P0:=rr f p).
 pose(old:=and_right _ _ _ (and_right _ _ _ node)).
 pose(base_edge:=and_left _ _ _ old).
 pose(tr:=ArithmeticLiftedPassInvariant.trace_out _ _ _ _ _ _ _ _ _ _ _ base_edge).
 pose proof(more _ own)as ml;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren,(valid_ext _ _ (grid_field p f)) in ml.
 pose proof(more _ other)as mr;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in mr.
 pose proof(more _ actual)as phys;rewrite ArithmeticLiftedPassFunctionality.seen_ren in phys.
 pose(same:=ArithmeticLiftedPassFunctionality.agree J(compare(grid P0)(rr f b)) _ _ _ _ _ _ _ (and_intro _ _ _ ml mr)tr phys).
 pose(relabel:=edge_mark J A P0(rn f n)(rn f t)(rn f l)(rn f g)(rn f h)(rn f u)z(rn f a)flag(and_right _ _ _ same)old).
 apply and_intro.
 - exact(ArithmeticDevelopedPhysicalQueryMotive.read_edge J(clocked Q Pol)X Z P w K Y addr D depth k arg P0 _ _ _ _ _ _ _ _ relabel).
 - eapply ArithmeticFusedOccurrenceCopySweep.edge_out;eapply and_left;eapply and_left;exact relabel.
Qed.

(** Replay the strictly smaller physical right child with its source-query monitor
    still attached. Functionality identifies the returned mark with slot ten. *)
Theorem at_right_query G Q Pol X Z P w K Y addr D depth k arg e kind s U (v b:fs)
 (p:=fixed e)(q:=family e)(d:=e 4)(A:=mon(clocked Q Pol)X Z P w K Y addr D depth k arg)
 (align:ArithmeticUniformSweep.aligned e)(outer:site G(clocked Q Pol)p q d(op kind)s U)
 (ih:derives G(prefix A e(app(s 2)(s 3))))(own:derives G(valid(grid p)))(other:derives G(valid b))(step:derives G(parts b bet v))
 (dep:derives G(Eq(v 0)(s 1)))(place:derives G(Eq(app(v 1)(v 2))(s 2)))
 (lab:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))(physical:derives G(obs q(v 0)(v 2)(v 8))):
 derives G(And(request X Z P w K Y addr D depth k arg p(v 0)(v 2)(v 4)(v 8)(v 10))(keeps p(v 0)(v 2)(v 4)(v 8)(v 10))).
Proof.
 assert(smaller:derives G(Le(Succ(v 2))(app(s 2)(s 3)))).
 { eapply transitive with(s 2).
   - eapply right_equality;[exact place|apply ArithmeticBinaryConstructors.second_bound].
   - apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound. }
 eapply(ArithmeticDevelopedEnclosingSweptRank.at_reachable G Q Pol p q d kind s U v _ outer dep place lab physical).
 intros J f g h more before scoped seen0;cbn[rename_formula];rewrite ArithmeticDevelopedPhysicalQueryMotive.request_ren,ArithmeticFusedOccurrenceCopySweepCode.keeps_ren.
 pose proof(more _ ih)as earlier;rewrite ArithmeticInductionSyntax.before_rename,ArithmeticRankedOccurrenceInduction.property_rename in earlier.
 destruct(ArithmeticUniformSweep.align_ren e f align)as [width [table0 rest]].
 assert(rk:derives J(rank(rr f e)(Succ(rn f d))(rn f(v 0))(rn f(v 2))(rn f(v 4))g h)).
 { unfold rank;rewrite width,table0;exact(and_left _ _ _ (and_left _ _ _ before)). }
 pose(permission:=ArithmeticRankedOccurrenceInduction.child J(motive A)(rr f e)_ _ _ _ _ _ _ earlier(more _ smaller)rk).
 pose(start:=and_intro _ _ _ (and_left _ _ _ before)(ArithmeticDevelopedPhysicalQueryMotive.enter J(clocked Q Pol)X Z P w K Y addr D depth k arg(rr f p)_ _ _ _ _(and_right _ _ _ before))).
 pose(done0:=ArithmeticUniformSweepInduction.use J A(rr f e)_ _ _ _ _ _ _ permission
   (and_intro _ _ _ (eq_reflexivity _ _)(and_intro _ _ _ start(and_intro _ _ _ scoped seen0)))).
 pose proof(more _ own)as ml;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren,(valid_ext _ _ (grid_field p f)) in ml.
 pose proof(more _ other)as mr;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in mr.
 pose proof(more _ step)as phys;rewrite ArithmeticLiftedPassFunctionality.observations_ren in phys.
 exact(observed_right J Q Pol X Z P w K Y addr D depth k arg(rr f p)(rr f b)(rn f d)(rn f(v 0))(rn f(v 2))(rn f(v 4))g h(rn f(v 8))(rn f(v 10))
  ml mr(and_left _ _ _ (and_right _ _ _ phys))done0).
Qed.

Local Abbreviation physical:=ArithmeticDevelopedEnclosingCalleeEdge.physical.
Local Abbreviation frameobs:=ArithmeticDevelopedEnclosingCalleeEdge.obs.
Local Abbreviation before:=ArithmeticDevelopedEnclosingCalleeEdge.before.
Local Abbreviation after:=ArithmeticDevelopedEnclosingCalleeEdge.after.
Local Abbreviation final_mark:=ArithmeticDevelopedEnclosingCalleeEdge.label.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation retained:=ArithmeticDevelopedEnclosingBodyOrigin.retained.
Local Definition box (b:fs):=(ArithmeticOccurrenceCopyCarrier.fields(b 3)(b 2)(b 5)(b 4)).
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.

Lemma selected_image G b x e t l A y hd fee L H a c up al bl
 (machine:derives G(valid b))(packet:derives G(retained b x e t l A y hd fee L H a c up al bl))
 (hit:derives G(picked(box b)(Succ Zero)c)):
 derives G(And(Eq y up)(Eq H e)).
Proof.
 eapply(ArithmeticFusedOccurrenceCopyBetaEdge.selected G(box b)(Succ Zero)up e c bl y H).
 - exact(and_right _ _ _ machine).
 - apply and_intro;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ packet))))|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ packet))))].
 - exact hit.
Qed.

(** The physical packet gives both the actual shift and the selected image.
    Reconstruct the read in a fresh rank observer, then use the recorded
    enclosing contraction to put it back in the actual sweep observer. *)
Theorem through_lift G (F:physical G) b (v:fs) w B T hd fee a c up al bl i j
 (r:=after F)(s:=before F)(n:=v 0)
 (cert:derives G(valid b))(packet:derives G(retained b(v 8)(v 10)(v 11)(v 17)(r 2)(r 3)hd fee(r 10)(r 11)a c up al bl))
 (hit:derives G(picked(box b)(Succ Zero)c))(m:derives G(model w))(rd:derives G(read w n(v 8)(v 10)i j))
 (mb:derives G(rm B T(Succ B)))(sc:derives G(raw T(Succ B)Scope[n;v 8])):
 derives G(And(read(pars(frameobs F))(Succ(s 1))(r 3)(r 11)i j)
                  (read(pars(frameobs F))(s 1)(r 9)(final_mark F)i j)).
Proof.
 pose(same:=selected_image G b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cert packet hit).
 pose(fr:=ArithmeticDevelopedEnclosingCalleeEdge.frame F).
 pose(bk:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(rt:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 pose(parent:=frameobs F).
 assert(m0:derives G(model(pars parent)))by exact(and_left _ _ _ (and_right _ _ _ bk)).
 assert(rb:derives G(ent(pars parent)(ArithmeticDevelopedEnclosingCalleeEdge.price F)(Succ(s 1))(r 3)(r 11)(r 13)(r 16)))by
   exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rt)))).
 assert(body:derives G(read(pars parent)(Succ(s 1))(r 3)(r 11)i j)).
 { eapply(supply G w B T(b 3)(b 2)n(v 8)(v 10)i j up _ m rd mb sc(and_left _ _ _ (and_right _ _ _ cert))(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ packet)))).
   intros K f W more mw shifted;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
   pose(at_body:=ArithmeticFusedOccurrenceCopyInterfaceUse.point K W(Succ(rn f n))(rn f up)(rn f(v 10))(rn f(r 3))(rn f(r 11))(rn f i)(rn f j)
      (more _ (and_left _ _ _ same))(more _ (and_right _ _ _ same))shifted).
   eapply(ArithmeticDevelopedTerminalOffset.register K W(rr f(pars parent))(Succ(rn f n))(Succ(rn f(s 1)))(rn f(r 3))(rn f(r 11))(rn f i)(rn f j)
    (rn f(ArithmeticDevelopedEnclosingCalleeEdge.price F))(rn f(r 13))(rn f(r 16))mw(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more m0)at_body).
   unfold ent in rb;lift rb more ArithmeticRankedRedexProgram.fact_rename. }
 apply and_intro;[exact body|exact(ArithmeticDevelopedEnclosingCalleeEdge.contract G F(pars parent)(Succ(s 1))i j m0 body)].
Qed.

Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub.
Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ad:=ArithmeticDevelopedPhysicalQueryMotive.address.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation both:=ArithmeticDevelopedSelectedBetaQueries.both.
Local Abbreviation source:=ArithmeticSelectedStampWitness.obs.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.

Theorem at_registered G Q Pol X0 Z0 P0 w0 K0 Y0 addr0 D0 depth k arg e kind s out (v b:fs)
 t0 l0 ux mx W g h
 (p:=fixed e)(q:=family e)(d:=e 4)(A:=mon(clocked Q Pol)X0 Z0 P0 w0 K0 Y0 addr0 D0 depth k arg)
 (sigma:=env p)(n:=v 0)(X:=sx sigma X0)(Z:=subst_term sigma Z0)(P:=sp sigma P0)(w:=ss sigma w0)
 (K:=subst_parameters sigma K0)(Y:=subst_parameters sigma Y0)(D:=subst_term sigma D0)(addr:=ad n(ss sigma addr0))
 (align:ArithmeticUniformSweep.aligned e)(outer:site G(clocked Q Pol)p q d(op kind)s out)
 (ih:derives G(prefix A e(app(s 2)(s 3))))(own:derives G(valid(grid p)))(other:derives G(valid b))(step:derives G(parts b bet v))
 (dep:derives G(Eq n(s 1)))(place:derives G(Eq(app(v 1)(v 2))(s 2)))(lab:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))
 (physical_run:derives G(obs q n(v 2)(v 8)))(root:derives G(Eq n(subst_term sigma depth)))
 (child:derives G(reg X Z P w addr t0 l0 ux mx W g h))(path:track G p(addr 4)ux mx n(v 2)(v 4)):
 derives G(And(both(source X)K Y(Succ n)(addr 1)D p n(subst_term sigma k)(subst_term sigma arg)W(v 2)(v 4)(v 8)(v 10))
              (keeps p n(v 2)(v 4)(v 8)(v 10))).
Proof.
 pose(raw0:=at_right_query G Q Pol X0 Z0 P0 w0 K0 Y0 addr0 D0 depth k arg e kind s out v b
   align outer ih own other step dep place lab physical_run).
 pose(active:=imp_elim _ _ _ (and_left _ _ _ raw0)root).
 destruct path as [[start stop]route].
 apply and_intro;[exact(ArithmeticDevelopedPhysicalSourceQueries.use G X Z P w K Y addr D p n(subst_term sigma k)(subst_term sigma arg)
  (v 2)(v 4)(v 8)(v 10)t0 l0 ux mx W g h active child start stop route)|exact(and_right _ _ _ raw0)].
Qed.

End ArithmeticDevelopedEnclosingCutoffLift.
Print Assumptions ArithmeticDevelopedEnclosingCutoffLift.at_raw_shift.
Print Assumptions ArithmeticDevelopedEnclosingCutoffLift.at_right_query.
Print Assumptions ArithmeticDevelopedEnclosingCutoffLift.selected_image.
Print Assumptions ArithmeticDevelopedEnclosingCutoffLift.through_lift.
Print Assumptions ArithmeticDevelopedEnclosingCutoffLift.at_registered.
