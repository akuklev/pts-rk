(** Invert the actual substitution and stamp copy when a previous root firing
    produced the application which a later root firing consumes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticPairDeductions ArithmeticBinaryConstructors
 ArithmeticTreeDeductions ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticStampCopyProgram ArithmeticStampCopyCases
 ArithmeticStampCopyViews ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticLiftedPassProgram
 ArithmeticLiftedPassCases ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassConstructors ArithmeticDevelopedRegisteredLeaf
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyBetaEdge
 ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedUnchangedDepth
 ArithmeticLiftedPassEdges ArithmeticUniformContractumSupply ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyRigid ArithmeticUniformRankedNodes ArithmeticFusedOccurrenceCopyDeep ArithmeticDevelopedClassifierOriginSuffix ArithmeticDevelopedClassifierOriginRight ArithmeticDevelopedClassifierFiring ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyPolicy ArithmeticUniformSweep ArithmeticUniformSweepInduction ArithmeticUniformSweepProvenance ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource ArithmeticInductionSyntax ArithmeticUniformStampObservers ArithmeticLiftedPassRows ArithmeticDevelopedObservedNode ArithmeticDevelopedKeptFiring ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedQuerySource ArithmeticDevelopedRegisteredChildren ArithmeticRankedLookupInterfaces ArithmeticSelectedStampWitness
 ArithmeticOffsetSubstitutionSetup ArithmeticClauseRenaming ArithmeticDomainSyntax ArithmeticArgumentPruning ArithmeticScopedRenaming ArithmeticCallBounds.
Module ArithmeticDevelopedPassOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation fs:=(nat->term).
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation packet:=ArithmeticLiftedPassCases.observations. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation box q:=(ArithmeticOccurrenceCopyCarrier.fields(q 3)(q 2)(q 5)(q 4)).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].
Local Ltac comps:=unfold rr in *;repeat rewrite rename_term_comp in *.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.

Definition retained p k u a t l F X g L B f x fl b :=
 And(Eq t(app f x))(And(Eq l(tag g fl b))
 (And(move p k u a f fl F L)(And(move p k u a x b X B)(And(Le(Succ x)t)(Le(Succ b)l))))).
Lemma retained_ren p k u a t l F X g L B f x fl b h:
 rename_formula h(retained p k u a t l F X g L B f x fl b)=
 retained(rr h p)(rn h k)(rn h u)(rn h a)(rn h t)(rn h l)(rn h F)(rn h X)(rn h g)(rn h L)(rn h B)(rn h f)(rn h x)(rn h fl)(rn h b).
Proof. unfold retained,tag;cbn[rename_formula rename_term];rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticCallSyntax.pair_rename,!ArithmeticOccurrenceCopyDescent.move_ren;reflexivity. Qed.

Local Lemma stored G p k u a t l F X g L B f x goal
 (m:derives G(models p))(body:derives G(Eq t(app f x)))
 (op:derives G(move p k u a t l(app F X)(tag g L B)))
 (go:forall J h fl b,ext G J h->
 derives J(retained(rr h p)(rn h k)(rn h u)(rn h a)(rn h t)(rn h l)(rn h F)(rn h X)(rn h g)(rn h L)(rn h B)(rn h f)(rn h x)fl b)->derives J(rename_formula h goal)):derives G goal.
Proof.
 pose(copy:=and_right _ _ _ op).
 assert(stamp:derives G(ArithmeticStampCopyProgram.copied(p 3)(p 2)a k(app f x)l(tag g L B)))by(eapply ArithmeticFactTransport.transport;[|exact copy];eqs).
 eapply(ArithmeticStampCopyCases.invert G(ArithmeticStampCopyViews.parameters(p 2)(p 3)(p 1)(p 0)));[exact(and_right _ _ _ m)|exact stamp|].
 intros J h more kind s ea ek et el er _ data;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 destruct kind as [|[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 unfold tag in er;rewrite !ArithmeticCallSyntax.pair_rename in er.
 pose(rate:=ArithmeticPairDeductions.first _ _ _ _ _ er).
 assert(old:derives J(Eq(rn h l)(tag(rn h g)(s 5)(s 6))))by(eapply transitivity;[apply symmetry;exact el|apply ArithmeticCallCongruence.pair_equal;[exact rate|apply eq_reflexivity]]).
 pose proof(more _ body)as src;cbn[rename_formula]in src;rewrite ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(more _ op)as deriv;rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticBinaryConstructors.binary_rename in deriv;unfold tag in deriv;rewrite !ArithmeticCallSyntax.pair_rename in deriv.
 pose proof(more _ m)as machine;rewrite ArithmeticOccurrenceCopyDescent.models_ren in machine.
 assert(lit:derives J(move(rr h p)(rn h k)(rn h u)(rn h a)(app(rn h f)(rn h x))(tag(rn h g)(s 5)(s 6))(app(rn h F)(rn h X))(tag(rn h g)(rn h L)(rn h B)))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ deriv)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ deriv)]];eqs. }
 pose(children:=and_right _ _ _ (ArithmeticOccurrenceCopyDescent.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ machine lit)).
 apply(go J h(s 5)(s 6)more);apply and_intro;[exact src|apply and_intro;[exact old|apply and_intro;[exact(and_left _ _ _ children)|apply and_intro;[exact(and_right _ _ _ children)|apply and_intro]]]].
 - eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact src|apply ArithmeticBinaryConstructors.second_bound].
 - eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact old|eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]].
Qed.

Definition routes G p k u a t l F X g L B goal :=
 (forall J f,ext G J f->derives J(picked(rr f p)(rn f k)(rn f t))->
   derives J(Eq(rn f u)(app(rn f F)(rn f X)))->derives J(Eq(rn f a)(tag(rn f g)(rn f L)(rn f B)))->derives J(rename_formula f goal))->
 (forall J h f x fl b,ext G J h->
   derives J(retained(rr h p)(rn h k)(rn h u)(rn h a)(rn h t)(rn h l)(rn h F)(rn h X)(rn h g)(rn h L)(rn h B)f x fl b)->derives J(rename_formula h goal))->derives G goal.

Theorem at_copy G p k u a t l F X g L B goal
 (m:derives G(models p))(op:derives G(move p k u a t l(app F X)(tag g L B))):routes G p k u a t l F X g L B goal.
Proof.
 intros selected keep.
 pose(cases:=ArithmeticFusedOccurrenceCopyChoice.at_binary G false p k u a t l(app F X)(tag g L B)F X m op(eq_reflexivity _ _)).
 eapply or_elim;[exact cases| |].
 - eapply(ArithmeticDevelopedRegisteredLeaf.split_head _ false t _ (here _ _)).
   intros J h f x more body;pose(lift:=fun A (b:derives G A)=>more A(under _ _ _ b)).
   pose proof(lift _ m)as machine;rewrite ArithmeticOccurrenceCopyDescent.models_ren in machine.
   pose proof(lift _ op)as deriv;rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticBinaryConstructors.binary_rename in deriv;unfold tag in deriv;rewrite !ArithmeticCallSyntax.pair_rename in deriv.
   eapply(stored J(rr h p)(rn h k)(rn h u)(rn h a)(rn h t)(rn h l)(rn h F)(rn h X)(rn h g)(rn h L)(rn h B)f x _ machine body deriv).
   intros K j fl b later receipt;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   eapply(keep K(fun i=>j(h i))(rn j f)(rn j x)fl b(ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ lift later));comps;unfold retained,move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel in receipt|-*;cbn beta in receipt|-*;repeat rewrite rename_term_comp in receipt;exact receipt.
 - pose(id:=fun n:nat=>n).
   match goal with |- derives (?A::?C) _=>pose(h:=here C A);assert(lift:ext G(A::C)id)by(intros B0 b0;unfold id;rewrite ArithmeticScopedRenaming.identity;apply under;exact b0)end.
   rewrite <-(ArithmeticScopedRenaming.identity goal);apply(selected _ id lift).
   + pose(y:=and_left _ _ _ h);pose proof(ArithmeticFusedOccurrenceCopyChoice.picked_ren p k t id)as cast;rewrite <-cast;rewrite ArithmeticScopedRenaming.identity;exact y.
   + unfold id;rewrite !ArithmeticClauseRenaming.term_identity;apply symmetry;exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ h))).
   + unfold id;rewrite !ArithmeticClauseRenaming.term_identity;apply symmetry;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h))).
Qed.

Theorem at_pass G q (v:fs) F X g L B goal
 (m:derives G(valid q))(op:derives G(packet q beta v))
 (term_at:derives G(Eq(v 12)(app F X)))(mark_at:derives G(Eq(v 13)(tag g L B))):
 routes G(box q)Zero(v 8)(v 10)(v 11)(v 17)F X g L B goal.
Proof.
 pose(cp:=and_right _ _ _ (and_right _ _ _ op)).
 eapply at_copy;[exact(and_right _ _ _ m)|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ cp)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ cp)];eqs.
Qed.

Theorem after_offsets G p q(v:fs)n F X g L B goal
 (m:derives G(valid q))(op:derives G(packet q beta v))
 (start:bounds G p(v 0)(v 12)(v 13))(stop:bounds G p n(app F X)(tag g L B))
 (path:derives G(ArithmeticDevelopedOffsetPrefix.path p(key(v 0)(v 12)(v 13))(key n(app F X)(tag g L B))))
 (level:derives G(Eq n(v 0))):routes G(box q)Zero(v 8)(v 10)(v 11)(v 17)F X g L B goal.
Proof.
 pose(same:=imp_elim _ _ _ (and_right _ _ _ (ArithmeticDevelopedUnchangedDepth.along _ _ _ _ _ _ _ _ start stop path))level).
 exact(at_pass _ _ _ _ _ _ _ _ _ m op(symmetry _ _ _ (and_left _ _ _ same))(symmetry _ _ _ (and_right _ _ _ same))).
Qed.
Local Abbreviation query:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation grant:=ClassifierCopyBranches.grant.
Local Abbreviation Q:=(ArithmeticFusedOccurrenceCopyShiftQuery.motive grant).
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation shape:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation seen:=ArithmeticLiftedPassRows.edge.
Local Abbreviation now:=ArithmeticDevelopedObservedNode.now.

(** A nonlambda output inherits the reached pair. A lambda output obtains a
    decorated read from the paid sweep on precisely this input and mark. *)
Lemma through_pass G p n t l u a i j
 (src:bounds G p n t l)(dst:derives G(now p n u a))(edge:derives G(seen p n t l u a))
 (pay:derives G(ArithmeticFusedOccurrenceCopyMotive.answers Q p n t l u a))
 (bi:derives G(Le i(rank p)))(bj:derives G(Le j(rank p)))(ask:derives G(query Q true p n t l i j)):
 derives G(query Q true p n u a i j).
Proof.
 pose(response:=ArithmeticFusedOccurrenceCopyRequests.use _ _ _ _ _ _ _ _ _ _ _ pay bi bj ask).
 pose(route:=ArithmeticDevelopedClassifierOriginSuffix.pass_path _ _ _ _ _ _ _ src(ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ dst)edge dst).
 destruct src as [[bn bt]bl].
 pose(start:=ArithmeticFusedOccurrenceCopyShiftQuery.extract _ _ _ _ _ _ _ _ bn bt bl ask).
 pose(finish:=ArithmeticDevelopedClassifierOriginSuffix.along _ _ _ _ _ _ _ _ _ _ _ start route).
 eapply or_elim;[apply(classical G(shape u))|apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;eapply imp_elim;[apply under;exact response|apply here]|].
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply ArithmeticFusedOccurrenceCopyShiftQuery.enter,under;exact finish|apply here].
Qed.

(** The original argument's own two formation grades are issued from its
    table row. If the returned body application selected this argument on its
    right, the ordinary strict prefix buys the later right-input key. *)
Section OriginalArgument.
Context (G:list formula) (X:ArithmeticSelectedStampWitness.settings)(Z:term)(P:ArithmeticOffsetSubstitutionSetup.parameters) (w z:fs) (x mark u a W g h A B ca i cb j book:term)
 (pol:ArithmeticRankedOccurrenceInduction.motive)(e:fs)(old:bool)(s r:fs)(L:ArithmeticOffsetSubstitutionSetup.parameters)
 (p:=ArithmeticUniformSweepInduction.fixed e)(q:=ArithmeticUniformSweepInduction.pass e)
 (M:=ArithmeticFusedOccurrenceCopyPolicy.observed Q pol)(n:=s 1)
 (aligned:ArithmeticUniformSweep.aligned e)
 (prior:derives G(ArithmeticInductionSyntax.before(ArithmeticRankedOccurrenceInduction.property(ArithmeticUniformSweepInduction.motive M)e)(ArithmeticUniformSweepBetaSource.app s)))
 (site:ArithmeticUniformSweepSite.site G M p q(e 4)(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (call:derives G(ArithmeticUniformSweepProvenance.call M p(e 4)old s r))
 (frame:ArithmeticUniformSweepBetaSource.frame G p old s(e 4)r L)
 (addr:derives G(Eq(p 29)book))(width:derives G(Eq(p 30)(ArithmeticFusedSelectedQuerySource.cap X w)))(tab:derives G(ArithmeticFusedSelectedIndexedTable.book X Z P w book))
 (original:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w z x mark u a W g h))
 (rt:ArithmeticDevelopedRegisteredChildren.track G p(z 4)u a n(s 3)(s 5))(root:derives G(Eq n(w 3)))
 (prod:derives G(Eq W(binary TPi A B)))(form:derives G(ArithmeticRankedLookupInterfaces.grades(ArithmeticSelectedStampWitness.obs X)(z 0)(z 1)A B ca i cb j))
 (input:derives G(Not(shape(s 3))))(bi:derives G(Le i(rank p)))(bj:derives G(Le j(rank p))).
Lemma at_earlier_argument : derives G(query Q true p n(r 6)(r 7)i j).
Proof.
 pose(ask:=ArithmeticDevelopedClassifierOriginRight.neutral_child_key G X Z P w p z x mark u a W g h n(s 3)(s 5)A B ca i cb j book addr width tab original rt root prod form input).
 pose(child:=and_right _ _ _ (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ call)).
 pose(rank0:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ frame))).
 pose(observed:=ArithmeticDevelopedObservedNode.at_entry G p(e 4)n(r 6)(r 7)(s 7)(r 8)rank0).
 exact(through_pass _ _ _ _ _ _ _ _ _ (snd(fst rt))observed child
      (ArithmeticDevelopedClassifierOriginRight.strict_right _ _ _ _ _ _ aligned site prior edges child) bi bj ask).
Qed.

Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation tbl:=ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation appl:=ArithmeticUniformSweepBetaSource.app.
Local Abbreviation lab:=ArithmeticUniformSweepBetaSource.label.

Theorem at_two_firings C amount flag fn child (s1 r1:fs) d1 old1 L1 C1 a1 h1
 (cp:derives G(cert(worker p s r(e 4))C amount flag))
 (body:derives G(Eq(r 3)(app fn child)))
 (right_pick:derives G(picked(tbl p s r(e 4)C)Zero child))
 (clock:derives G(Eq n(s1 1)))(placed:derives G(Eq(r 9)(appl s1)))(stamp:derives G(Eq amount(lab s1)))
 (call1:derives G(ArithmeticUniformSweepProvenance.call M p d1 old1 s1 r1))
 (frame1:ArithmeticUniformSweepBetaSource.frame G p old1 s1 d1 r1 L1)
 (cp1:derives G(cert(worker p s1 r1 d1)C1 a1 h1))
 (selected1:derives G(picked(tbl p s1 r1 d1 C1)Zero(r1 3)))(head:derives G(shape(r1 9))):
 derives G(ArithmeticFusedOccurrenceCopyInterface.reading(ArithmeticUniformRankedNodes.pars p)(s1 1)(r1 9)a1 i j).
Proof.
 pose(physical:=ArithmeticFusedOccurrenceCopyBetaEdge.inner G p(e 4)old s r L C amount flag frame cp).
 pose(box0:=tbl p s r(e 4)C).
 assert(mv0:derives G(move box0 Zero(r 6)(r 7)(r 3)(r 11)(appl s1)(lab s1))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ physical))]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ physical))]];eqs. }
 assert(place:derives G(And(Eq(s1 3)(r 6))(Eq(s1 5)(r 7)))).
 { eapply(stored G box0 Zero(r 6)(r 7)(r 3)(r 11)(s1 2)(s1 3)(s1 10)(s1 4)(s1 5)fn child _ (and_left _ _ _ physical) body mv0).
   intros J f fl b more src.
   pose proof(more _ (and_left _ _ _ physical))as mdl;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mdl.
   pose proof(more _ right_pick)as pick;rewrite ArithmeticFusedOccurrenceCopyChoice.picked_ren in pick.
   exact(ArithmeticFusedOccurrenceCopyBetaEdge.selected _ _ _ _ _ _ _ _ _ mdl(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ src))))pick). }
 pose(at0:=ArithmeticUniformSweepInduction.move _ Q p Zero n(r 6)(r 7)i j Zero(s1 1)(s1 3)(s1 5)i j
  (eq_reflexivity _ _)clock(symmetry _ _ _ (and_left _ _ _ place))(symmetry _ _ _ (and_right _ _ _ place))(eq_reflexivity _ _)(eq_reflexivity _ _)at_earlier_argument).
 pose(out:=ArithmeticFusedOccurrenceCopyBetaEdge.inner G p d1 old1 s1 r1 L1 C1 a1 h1 frame1 cp1).
 pose(eq1:=ArithmeticFusedOccurrenceCopyBetaEdge.selected _ _ _ _ _ _ _ _ _ (and_left _ _ _ out)(and_right _ _ _ out)selected1).
 pose(pay:=ArithmeticFusedOccurrenceCopyDeep.at_argument _ _ _ _ _ _ _ _ call1).
 pose(rd:=ArithmeticFusedOccurrenceCopyRequests.use _ _ _ _ _ _ _ _ _ _ _ pay bi bj at0).
 eapply ArithmeticFusedOccurrenceCopyInterfaceUse.point;[exact(and_left _ _ _ eq1)|exact(and_right _ _ _ eq1)|].
 eapply imp_elim;[exact rd|eapply ArithmeticFusedOccurrenceCopyRigid.change;[exact(and_left _ _ _ eq1)|exact head]].
Qed.
End OriginalArgument.
End ArithmeticDevelopedPassOrigin.
Print Assumptions ArithmeticDevelopedPassOrigin.at_pass.
Print Assumptions ArithmeticDevelopedPassOrigin.after_offsets.
Print Assumptions ArithmeticDevelopedPassOrigin.through_pass.
Print Assumptions ArithmeticDevelopedPassOrigin.at_earlier_argument.
Print Assumptions ArithmeticDevelopedPassOrigin.at_two_firings.
