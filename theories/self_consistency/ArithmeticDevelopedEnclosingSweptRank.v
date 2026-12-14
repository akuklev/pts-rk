(** Replaying the right child of the earlier application uses the enclosing
    sweep's single predecessor clock. Its input and output have the same grade.
    The lifted pass identifies both child marks. The original offer then
    determines the fee used in the retained body’s cutoff-one guard. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticOrderDeductions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticScopeViews
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticQuantifierBlocks
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticDomainSyntax ArithmeticGroundHornSyntax
 ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction
 ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformSweepActions ArithmeticUniformSweepChildren
 ArithmeticRankStampShiftFrame ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepStep
 ArithmeticUniformSweepWitness ArithmeticUniformSweepInduction ArithmeticUniformSweep ArithmeticLiftedPassStorage
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassConstructors ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassFunctionality
 ArithmeticLiftedPassCases ArithmeticLiftedPassProgram ArithmeticLiftedPassRows ArithmeticUniformSweepBetaSource
 ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedOriginRules ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyDeep
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopySweep ArithmeticDevelopedEnclosingCalleeEdge
 ArithmeticDevelopedEnclosingCallerChildren ArithmeticParallelPassObservation ArithmeticParallelPassNodeAgreement
 ArithmeticFusedSymbolicSweepErasure ArithmeticDevelopedPhysicalCopyRules ArithmeticOriginalApplicationOccurrences
 ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedRegisteredChildren ArithmeticSelectedStampWitness
 ArithmeticOffsetSubstitutionSetup ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyInterface
 ArithmeticSelectedStampProgram ArithmeticDevelopedEnclosingBodyOrigin.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyPrices
 ArithmeticFusedOccurrenceCopyOffers ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticGuardedStampViews ArithmeticSelectedStampViews ArithmeticGuardedStampProgram ArithmeticUniformLambdaView
 ArithmeticOffsetShiftEnvelopes ArithmeticFusedRetainedLambda ArithmeticStampCopyProgram
 ArithmeticFusedPathDeclarationNestedReturn ArithmeticCallCongruence ArithmeticDevelopedObservedNode.
Module ArithmeticDevelopedEnclosingSweptRank.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation cap:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation bank:=ArithmeticUniformStampObservers.models. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation rank:=ArithmeticRankedRedexCases.entry. Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid. Local Abbreviation bet:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation scope:=ArithmeticUniformSweepInduction.scope. Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed. Local Abbreviation supplied:=ArithmeticUniformSweepSite.supplied.
Local Abbreviation origin:=ArithmeticUniformSweepWitness.origin. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation parts:=ArithmeticLiftedPassCases.observations. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation eb:=ArithmeticBoundedQuantifierBlocks.exists_block.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].

Definition paid p d n t l u a:=eb 3(cap p)
 (And(row(rr(fun k=>3+k)p)(Succ(up 3 d))(up 3 n)(up 3 t)(up 3 l)(Var 2)(Var 1))
     (row(rr(fun k=>3+k)p)(up 3 d)(up 3 n)(up 3 u)(up 3 a)(Var 2)(Var 0))).
Lemma paid_ren p d n t l u a f:rename_formula f(paid p d n t l u a)=
 paid(rr f p)(rn f d)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a).
Proof.
 unfold paid;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticUniformStampObservers.rank_ren;f_equal.
 cbn[rename_formula];rewrite !ArithmeticUniformStampObservers.row_ren;cbn[rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;apply ArithmeticUniformSweepActions.row_ext;intro i;apply ArithmeticBoundedClauseSyntax.up_rename.
Qed.
Lemma book G p d n t l u a g h flag
 (before:derives G(row p(Succ d)n t l g h))(after:derives G(row p d n u a g flag)):derives G(paid p d n t l u a).
Proof.
 pose(v:=fun i=>nth i[flag;h;g]Zero).
 eapply(ArithmeticWitnessAssignments.witnesses G 3(cap p)_ v).
 - intros [|[|[|i]]] small;try lia;
   first[exact(ArithmeticRankedCompactRows.field G(pars p)d n u a g flag 5(and_left _ _ _ after))|
     exact(ArithmeticRankedCompactRows.field G(pars p)(Succ d)n t l g h 5(and_left _ _ _ before))|
     exact(ArithmeticRankedCompactRows.field G(pars p)d n u a g flag 4(and_left _ _ _ after))].
 - cbn[subst_formula];rewrite !ArithmeticUniformSweepActions.row_sub;cbn[subst_term];
   rewrite !ArithmeticLocalAssignments.assign_up;rewrite !(ArithmeticUniformSweepActions.row_ext _ p _ _ _ _ _ _ (fun k=>ArithmeticLocalAssignments.assign_up 3 v(p k))).
   exact(and_intro _ _ _ before after).
Qed.
Lemma open_paid G p d n t l u a goal (payment:derives G(paid p d n t l u a))
 (use:forall J f g h flag,ext G J f->
   derives J(row(rr f p)(Succ(rn f d))(rn f n)(rn f t)(rn f l)g h)->
   derives J(row(rr f p)(rn f d)(rn f n)(rn f u)(rn f a)g flag)->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3);[|exact payment].
 unfold ArithmeticQuantifierBlocks.raise;eapply(use _ (fun i=>3+i)(Var 2)(Var 1)(Var 0));
 [apply ArithmeticSourceModelWitnesses.under_block|eapply and_left;apply here|eapply and_right;apply here].
Qed.

Local Lemma move_row G p d n t l g h D N T L V H
 (ed:derives G(Eq d D))(en:derives G(Eq n N))(et:derives G(Eq t T))(el:derives G(Eq l L))
 (eg:derives G(Eq g V))(eh:derives G(Eq h H))(before:derives G(row p d n t l g h)):
 derives G(row p D N T L V H).
Proof.
 apply and_intro;[|apply and_intro];eapply ArithmeticFactTransport.transport;
 [|exact(and_left _ _ _ before)| |exact(and_left _ _ _ (and_right _ _ _ before))| |exact(and_right _ _ _ (and_right _ _ _ before))];eqs.
Qed.

(** This is the subpass result already available at UniformSweepBinary.both,
    before the enclosing call packages its two child outputs. The stored
    input to the comparison table includes both the term and the old mark. *)
Local Definition compare (p q:fs) i:=match i with
 |0=>p 0|1=>p 1|2=>p 2|3=>p 3|4=>p 4|5=>p 5|S(S(S(S(S(S j)))))=>q j end.
Theorem at_child_output G A p b d n t l g h u a
 (model:derives G(valid(grid p)))(recorded:derives G(valid b))
 (before:derives G(row p(Succ d)n t l g h))(actual:derives G(seen b n t l u a))
 (run:derives G(ArithmeticUniformSweepWitness.output(ArithmeticLiftedPassInvariant.decorate A)p d n t l g h u)):
 derives G(paid p d n t l u a).
Proof.
 eapply ArithmeticUniformSweepWitness.open_output;[exact run|];intros J f z flag more node;rewrite paid_ren.
 pose(e:=ArithmeticLiftedPassInvariant.trace_out _ A _ _ _ _ _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ node))).
 pose proof(more _ actual)as phys;rewrite ArithmeticLiftedPassFunctionality.seen_ren in phys.
 pose proof(more _ recorded)as mr;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in mr.
 pose proof(more _ model)as ml;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in ml.
 assert(sweep:derives J(seen(rr f(grid p))(rn f n)(rn f t)(rn f l)(rn f u)z)).
 {unfold seen;change(derives J(ArithmeticLiftedPassProgram.fact(rn f(p 14))(rn f(ArithmeticLiftedPassStorage.size p(p 11)))(rn f n)(rn f t)(rn f l)(rn f u)z));
   rewrite ArithmeticLiftedPassStorage.size_ren;exact e. }
 pose(same:=ArithmeticLiftedPassFunctionality.agree J(compare(rr f(grid p))(rr f b)) _ _ _ _ _ _ _
  (and_intro _ _ _ ml mr)sweep phys).
 pose proof(more _ before)as pre;rewrite ArithmeticUniformStampObservers.row_ren in pre.
 eapply(book J _ _ _ _ _ _ _ _ _ flag pre).
 eapply move_row;[| | |exact(and_right _ _ _ same)| | |exact(and_left _ _ _ (and_left _ _ _ node))];apply eq_reflexivity.
Qed.

Local Abbreviation alg:=ArithmeticUniformSweepProvenance.rules.
Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation lexical:=ArithmeticFusedSelectedOrigins.all.

(** The lexical selector and the occurrence tree both descend to an original
    application child before any sweep is performed. Neither lookup needs a
    price at the child's output. *)
Local Lemma child_origin G Q Pol p n f x k l b g h child_g child_h (right:bool)
 (m:derives G(bank p))(original:derives G(origin(clocked Q Pol)p n(app f x)(tag k l b)g h)):
 derives G(origin(clocked Q Pol)p n(if right then x else f)(if right then b else l)child_g child_h).
Proof.
 assert(old:derives G(origin lex p n(app f x)(tag k l b)g h))by(do 5 eapply and_left;exact original).
 pose(seeds:=ArithmeticFusedSelectedOrigins.origin_out _ _ _ _ _ _ _ old).
 pose(s:=fun i=>match i with 1=>n|2=>f|3=>x|4=>l|5=>b|10=>k|_=>Zero end).
 pose(one:=ArithmeticFusedSelectedOriginRules.descend_one G p false false s right m seeds).
 pose(tree:=ArithmeticFusedOccurrenceCopyDeep.root G (ArithmeticFusedOccurrenceCopyPolicy.gate Pol) Q p n(app f x)(tag k l b)g h original).
 pose(kids:=ArithmeticFusedOccurrenceCopyTreeLive.children G Q p false false n f x l b k Zero tree).
 apply ArithmeticLiftedPassInvariant.origin_in,ArithmeticFusedOccurrenceCopySweep.origin_in,ArithmeticFusedOccurrenceCopyDeep.install.
 - apply ArithmeticFusedOccurrenceCopyPolicy.origin_in,ArithmeticFusedSelectedOrigins.origin_in;destruct right;exact one.
 - destruct right;[exact(and_right _ _ _ kids)|exact(and_left _ _ _ kids)].
Qed.

Local Definition pick (right:bool)(l r:term):=if right then r else l.
Local Lemma child_row (right:bool) G p d n f x k l b g h goal
 (m:derives G(bank p))(src:derives G(row p d n(app f x)(tag k l b)g h))
 (use:forall J z v j,ext G J z->derives J(row(rr z p)(rn z d)(rn z n)(rn z(pick right f x))(rn z(pick right l b))v j)->
  derives J(rename_formula z goal)):derives G goal.
Proof.
 eapply(ArithmeticRankedRedexCases.invert G(pars p)d n(app f x)(tag k l b)g h goal
  (and_left _ _ _ (and_right _ _ _ m))(and_left _ _ _ src)).
 intros J z more kind s fits ed en et el eg eh side children.
 rewrite ArithmeticBinaryConstructors.binary_rename in et;unfold tag in el;rewrite !ArithmeticCallSyntax.pair_rename in el.
 destruct kind as [[]|[]|bit];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 pose proof(more _ src)as parent;rewrite ArithmeticUniformStampObservers.row_ren,ArithmeticBinaryConstructors.binary_rename in parent;
  unfold tag in parent;rewrite !ArithmeticCallSyntax.pair_rename in parent.
 pose proof(more _ m)as m1;rewrite ArithmeticUniformStampObservers.models_ren in m1.
 pose(node:=ArithmeticRankedRedexProgram.Application bit).
 pose(orig:=move_row _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (symmetry _ _ _ ed)(symmetry _ _ _ en)(symmetry _ _ _ et)(symmetry _ _ _ el)(symmetry _ _ _ eg)(symmetry _ _ _ eh)parent).
 pose(both:=ArithmeticUniformSweepChildren.rows J(rr z p)false bit s m1 orig children).
 pose(labels:=ArithmeticPairDeductions.second _ _ _ _ _ el).
 destruct right.
 - eapply(use J z(s 7)(s 8)more);eapply move_row;
   [exact ed|exact en|exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et)|
    exact(ArithmeticPairDeductions.second _ _ _ _ _ labels)|apply eq_reflexivity|apply eq_reflexivity|exact(and_right _ _ _ both)].
 - eapply(use J z(s 6)(ArithmeticRankedRedexCases.first_flag node s)more);eapply move_row;
   [exact ed|exact en|exact(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et)|
    exact(ArithmeticPairDeductions.first _ _ _ _ _ labels)|apply eq_reflexivity|apply eq_reflexivity|exact(and_left _ _ _ both)].
Qed.
Local Lemma grid_field p f i:rr f(grid p)i=grid(rr f p)i.
Proof. destruct i as [|[|[|[|[|i]]]]];[exact(ArithmeticLiftedPassStorage.size_ren p(p 11)f)|reflexivity|reflexivity|reflexivity|reflexivity|exact(ArithmeticLiftedPassStorage.bound_ren p(p 11)f)]. Qed.
Local Lemma valid_ext p q (E:forall i,p i=q i):valid p=valid q.
Proof. unfold valid,ArithmeticLiftedPassConstructors.tables;repeat rewrite E;reflexivity. Qed.

Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation tracked:=ArithmeticUniformSweepWitness.tracked.
Local Abbreviation er:=ArithmeticDevelopedEnclosingCallerChildren.endpoints.

(** Obtain the full predecessor request from the enclosing application. The
    ranked input, lexical origin and hereditary query tree all belong to this
    chosen grandchild. The offer belongs to their common source application. *)
Local Lemma child_request (right:bool) G Q Pol p q d kind s u (v:fs) y goal
 (outer:site G(clocked Q Pol)p q d(op kind)s u)
 (dep:derives G(Eq(v 0)(s 1)))(term_at:derives G(Eq(app(v 1)(v 2))(s 2)))
 (label_at:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))
 (t:=pick right(v 1)(v 2))(l:=pick right(v 3)(v 4))
 (real:derives G(obs q(v 0)t y))
 (use:forall J f g h,ext G J f->
  derives J(tracked(clocked Q Pol)(rr f p)(Succ(rn f d))(rn f(v 0))(rn f t)(rn f l)g h)->
  derives J(scope(rr f p)(rn f(v 0))(rn f t))->
  derives J(obs(rr f q)(rn f(v 0))(rn f t)(rn f y))->
  derives J(ArithmeticFusedOccurrenceCopyOffers.offers Q(rr f p)(rn f(v 0))(app(rn f(v 1))(rn f(v 2)))(tag(rn f(v 5))(rn f(v 3))(rn f(v 4))))->
  derives J(Le(rn f(v 5))(cap(rr f p)))->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 pose(m:=and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 outer)).
 pose(input:=ArithmeticUniformSweepChildren.rows G p false kind s m(ArithmeticUniformSweepSite.parent outer)(ArithmeticUniformSweepSite.checked outer)).
 pose(flag:=ArithmeticRankedRedexCases.first_flag(op kind)s).
 assert(left:derives G(row p(Succ d)(v 0)(app(v 1)(v 2))(tag(v 5)(v 3)(v 4))(s 6)flag)).
 {eapply move_row;[exact(ArithmeticUniformSweepSite.cap outer)|apply symmetry;exact dep|apply symmetry;exact term_at|
   apply symmetry;exact label_at|apply eq_reflexivity|apply eq_reflexivity|exact(and_left _ _ _ input)]. }
 pose(seed:=child_origin G Q Pol p(s 1)(s 2)(s 3)(s 10)(s 4)(s 5)(s 10)Zero(s 6)flag false m(ArithmeticUniformSweepSite.before outer)).
 assert(inner:derives G(origin(clocked Q Pol)p(v 0)(app(v 1)(v 2))(tag(v 5)(v 3)(v 4))(s 6)flag)).
 {eapply ArithmeticUniformSweepInduction.move;[apply eq_reflexivity|apply symmetry;exact dep|apply symmetry;exact term_at|
   apply symmetry;exact label_at|apply eq_reflexivity|apply eq_reflexivity|exact seed]. }
 pose(scopes:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ _ _ _
   (and_left _ _ _ m)(ArithmeticUniformSweepSite.source_scoped outer)).
 assert(sc:derives G(scope p(v 0)(app(v 1)(v 2)))).
 {eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ scopes)];eqs. }
 pose(both_scoped:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ _ _ _ (and_left _ _ _ m)sc).
 assert(sx:derives G(scope p(v 0)t))by(destruct right;[exact(and_right _ _ _ both_scoped)|exact(and_left _ _ _ both_scoped)]).
 pose(tree:=ArithmeticFusedOccurrenceCopyDeep.root G (ArithmeticFusedOccurrenceCopyPolicy.gate Pol) Q p _ _ _ _ _ inner).
 pose(grant:=and_left _ _ _ (ArithmeticFusedOccurrenceCopyTreeLive.origin G Q p _ _ _ tree)).
 assert(room:derives G(Le(v 5)(cap p))).
 {eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|
  exact(ArithmeticRankedCompactRows.field G(pars p)(Succ d)(v 0)(app(v 1)(v 2))(tag(v 5)(v 3)(v 4))(s 6)flag 3 (and_left _ _ _ left))]. }
 eapply(child_row right G p(Succ d)(v 0)(v 1)(v 2)(v 5)(v 3)(v 4)(s 6)flag goal m left).
 intros J f g h more at_right;apply(use J f g h more).
 - apply and_intro;[exact at_right|].
   pose proof(more _ inner)as inner1;rewrite ArithmeticUniformSweepWitness.origin_ren,ArithmeticBinaryConstructors.binary_rename in inner1;
    unfold tag in inner1;rewrite !ArithmeticCallSyntax.pair_rename in inner1.
   pose proof(more _ m)as m1;rewrite ArithmeticUniformStampObservers.models_ren in m1.
   destruct right;
    [exact(child_origin J Q Pol(rr f p) _ _ _ _ _ _ _ _ g h true m1 inner1)
    |exact(child_origin J Q Pol(rr f p) _ _ _ _ _ _ _ _ g h false m1 inner1)].
 - pose proof(more _ sx)as ss;unfold scope in ss;rewrite ArithmeticCheckerFacts.fact_rename in ss;exact ss.
 - pose proof(more _ real)as oo;rewrite ArithmeticParallelPassObservation.obs_rename in oo;exact oo.
 - pose proof(more _ grant)as asked;rewrite ArithmeticFusedOccurrenceCopyOffers.offers_ren,ArithmeticBinaryConstructors.binary_rename in asked;
   unfold tag in asked;rewrite !ArithmeticCallSyntax.pair_rename in asked;exact asked.
 - rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(more _ room).
Qed.

Theorem at_reachable G Q Pol p q d kind s u (v:fs) goal
 (outer:site G(clocked Q Pol)p q d(op kind)s u)
 (dep:derives G(Eq(v 0)(s 1)))(term_at:derives G(Eq(app(v 1)(v 2))(s 2)))
 (label_at:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))
 (real:derives G(obs q(v 0)(v 2)(v 8)))
 (use:forall J f g h,ext G J f->
  derives J(tracked(clocked Q Pol)(rr f p)(Succ(rn f d))(rn f(v 0))(rn f(v 2))(rn f(v 4))g h)->
  derives J(scope(rr f p)(rn f(v 0))(rn f(v 2)))->
  derives J(obs(rr f q)(rn f(v 0))(rn f(v 2))(rn f(v 8)))->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 eapply(child_request true G Q Pol p q d kind s u v(v 8)goal outer dep term_at label_at real).
 intros J f g h more row0 sc seen0 _ _;exact(use J f g h more row0 sc seen0).
Qed.
Local Abbreviation fixed:=ArithmeticUniformSweepInduction.fixed.
Local Abbreviation family:=ArithmeticUniformSweepInduction.pass.
Local Abbreviation motive:=ArithmeticUniformSweepInduction.motive.
Local Abbreviation payload:=ArithmeticUniformSweepWitness.payload.
Local Abbreviation output:=ArithmeticUniformSweepWitness.output.
Local Abbreviation prefix A e t:=(ArithmeticInductionSyntax.before(ArithmeticRankedOccurrenceInduction.property(motive A)e)t).

(** An observer can refine the paid sweep with additional edge queries.
    The input needs only its mode-zero introduction; the output uses only
    the rank and decorated transition of the base sweep. *)
Local Lemma replay J base A e root n t l g h u
 (p:=fixed e)(q:=family e)(d:=e 4)
 (aligned:ArithmeticUniformSweep.aligned e)(ih:derives J(prefix A e root))(smaller:derives J(Le(Succ t)root))
 (enter:forall G p1 n1 t1 l1 g1 h1,derives G(origin base p1 n1 t1 l1 g1 h1)->derives G(origin A p1 n1 t1 l1 g1 h1))
 (forget:forall G p1 d1 n1 t1 l1 g1 h1 y a flag,derives G(payload A p1 d1 n1 t1 l1 g1 h1 y a flag)->derives G(payload base p1 d1 n1 t1 l1 g1 h1 y a flag))
 (before:derives J(tracked base p(Succ d)n t l g h))(scope0:derives J(scope p n t))(obs0:derives J(obs q n t u)):
 derives J(output base p d n t l g h u).
Proof.
 destruct aligned as [width [table rest]].
 assert(ranked:derives J(rank e(Succ d)n t l g h)).
 {unfold rank;rewrite width,table;exact(and_left _ _ _ (and_left _ _ _ before)). }
 pose(act:=ArithmeticRankedOccurrenceInduction.child J(motive A)e root(Succ d)n t l g h ih smaller ranked).
 pose(req0:=and_intro _ _ _ (and_left _ _ _ before)(enter J p _ _ _ _ _ (and_right _ _ _ before))).
 pose(done0:=ArithmeticUniformSweepInduction.use J A e(Succ d)n t l g h u act
   (and_intro _ _ _ (eq_reflexivity _ _)(and_intro _ _ _ req0(and_intro _ _ _ scope0 obs0)))).
 eapply ArithmeticUniformSweepWitness.open_output;[exact done0|];intros K j a flag later obs1;rewrite ArithmeticUniformSweepWitness.output_ren.
 pose(node:=forget K _ _ _ _ _ _ _ _ _ _ obs1).
 exact(ArithmeticUniformSweepWitness.pack K base _ _ _ _ _ _ _ _ a flag (and_left _ _ _ node)(and_right _ _ _ node)).
Qed.
Local Lemma at_prefix G Q Pol A e kind s u (v b:fs)
 (p:=fixed e)(q:=family e)(d:=e 4)(base:=clocked Q Pol)
 (aligned:ArithmeticUniformSweep.aligned e)(outer:site G base p q d(op kind)s u)
 (ih:derives G(prefix A e(app(s 2)(s 3))))
 (enter:forall J p1 n t l g h,derives J(origin base p1 n t l g h)->derives J(origin A p1 n t l g h))
 (forget:forall J p1 d1 n t l g h y a flag,derives J(payload A p1 d1 n t l g h y a flag)->
     derives J(payload base p1 d1 n t l g h y a flag))
 (own:derives G(valid(grid p)))(other:derives G(valid b))(steps:derives G(parts b bet v))
 (dep:derives G(Eq(v 0)(s 1)))(term_at:derives G(Eq(app(v 1)(v 2))(s 2)))
 (label_at:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))(real:derives G(obs q(v 0)(v 2)(v 8))):
 derives G(paid p d(v 0)(v 2)(v 4)(v 8)(v 10)).
Proof.
 assert(smaller:derives G(Le(Succ(v 2))(app(s 2)(s 3)))).
 { eapply ArithmeticOrderDeductions.transitive with(s 2).
   - eapply ArithmeticOrderDeductions.right_equality;[exact term_at|apply ArithmeticBinaryConstructors.second_bound].
   - apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound. }
 eapply(at_reachable G Q Pol p q d kind s u v _ outer dep term_at label_at real).
 intros J f g h more before scope0 obs0;rewrite paid_ren.
 pose proof(more _ ih)as previous;rewrite ArithmeticInductionSyntax.before_rename,ArithmeticRankedOccurrenceInduction.property_rename in previous.
 pose(base_run:=replay J base A(rr f e)_ _ _ _ g h _ (ArithmeticUniformSweep.align_ren e f aligned)previous(more _ smaller)enter forget before scope0 obs0).
 pose proof(more _ own)as ml;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren,(valid_ext _ _ (grid_field p f)) in ml.
 pose proof(more _ other)as mr;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in mr.
 pose proof(more _ steps)as actual;rewrite ArithmeticLiftedPassFunctionality.observations_ren in actual.
 eapply(at_child_output J _ _ _ _ _ _ _ _ _ _ _ ml mr (and_left _ _ _ before)(and_left _ _ _ (and_right _ _ _ actual))base_run).
Qed.

Theorem at_placed G Q Pol e kind s u (v b:fs)
 (p:=fixed e)(q:=family e)(d:=e 4)(A:=clocked Q Pol)
 (aligned:ArithmeticUniformSweep.aligned e)(outer:site G A p q d(op kind)s u)
 (ih:derives G(prefix A e(app(s 2)(s 3))))
 (own:derives G(valid(grid p)))(other:derives G(valid b))(steps:derives G(parts b bet v))
 (dep:derives G(Eq(v 0)(s 1)))(term_at:derives G(Eq(app(v 1)(v 2))(s 2)))
 (label_at:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))(real:derives G(obs q(v 0)(v 2)(v 8))):
 derives G(paid p d(v 0)(v 2)(v 4)(v 8)(v 10)).
Proof. eapply(at_prefix G Q Pol A e kind s u v b aligned outer ih);[intros;assumption|intros;assumption|exact own|exact other|exact steps|exact dep|exact term_at|exact label_at|exact real]. Qed.

Theorem at_monitored G Q Pol X Z P w K Y addr D depth k arg e kind s u (v b:fs)
 (p:=fixed e)(q:=family e)(d:=e 4)(base:=clocked Q Pol)
 (A:=ArithmeticDevelopedPhysicalQueryMotive.monitor base X Z P w K Y addr D depth k arg)
 (aligned:ArithmeticUniformSweep.aligned e)(outer:site G base p q d(op kind)s u)
 (ih:derives G(prefix A e(app(s 2)(s 3))))
 (own:derives G(valid(grid p)))(other:derives G(valid b))(steps:derives G(parts b bet v))
 (dep:derives G(Eq(v 0)(s 1)))(term_at:derives G(Eq(app(v 1)(v 2))(s 2)))
 (label_at:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))(real:derives G(obs q(v 0)(v 2)(v 8))):
 derives G(paid p d(v 0)(v 2)(v 4)(v 8)(v 10)).
Proof.
 exact(at_prefix G Q Pol A e kind s u v b aligned outer ih
  (fun J=>ArithmeticDevelopedPhysicalQueryMotive.enter J base X Z P w K Y addr D depth k arg)
  (fun J=>ArithmeticDevelopedPhysicalQueryMotive.base_child J base X Z P w K Y addr D depth k arg)
  own other steps dep term_at label_at real).
Qed.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation pi:=(binary TPi).
Local Lemma placed_endpoints G A p q d kind s r b v
 (outer:site G A p q d(op kind)s(r 9))(links:derives G(ArithmeticUniformSweepProvenance.call_edges q kind s r))
 (model:derives G(valid b))(action:derives G(parts b bet v))
 (dep:derives G(Eq(v 0)(s 1)))(term_at:derives G(Eq(app(v 1)(v 2))(s 2))):
 derives G(er p q v).
Proof.
 pose(sup:=ArithmeticUniformSweepSite.supplied0 outer).
 pose(raw0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ links))).
 pose(raw1:=ArithmeticParallelPassNodeAgreement.input _ _ _ _ _ _ (symmetry _ _ _ term_at)raw0).
 pose(real:=ArithmeticFusedSymbolicSweepErasure.depth_at _ _ _ _ _ _ (symmetry _ _ _ dep)raw1).
 pose(kids:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ _ _ _
   (and_left _ _ _ (and_left _ _ _ sup))(ArithmeticUniformSweepSite.source_scoped outer)).
 assert(sc:derives G(scope p(v 0)(app(v 1)(v 2)))).
 {eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ kids)];eqs. }
 exact(ArithmeticDevelopedEnclosingCallerChildren.at_children G p q b d v _ sup model action sc real).
Qed.
Definition located G X Z P w a p (q b:fs) d f x W n t l A B mu hd fee L H goal:=
 forall J j v,ext G J j->
 (forall i,i<ArithmeticLiftedPassProgram.arity bet->derives J(Le(v i)(rn j(b 0))))->
 derives J(Eq(v 0)(rn j n))->derives J(Eq(app(v 1)(v 2))(rn j t))->
 derives J(Eq(tag(v 5)(v 3)(v 4))(rn j l))->
 derives J(Eq(v 12)(lam(rn j A)(rn j B)))->derives J(Eq(v 13)(rn j mu))->
 derives J(parts(rr j b)bet v)->
 derives J(paid(rr j p)(rn j d)(v 0)(v 2)(v 4)(v 8)(v 10))->
 ArithmeticDevelopedEnclosingCallerChildren.from_children J(rx j X)(rn j Z)(rp j P)(rr j w)(rr j a)(rr j p)(rr j q)(rr j b)
 (rn j f)(rn j x)(rn j W)(rn j n)v(rn j A)(rn j B)(rn j hd)(rn j fee)(rn j L)(rn j H)(rename_formula j goal).

Theorem at_caller G X Z P w K Y a D I U V C oh th F T R budget room ctrl e kind s r F0 cp mark flag Q Pol
 f x y W label raw0 old g h goal
 (p:=fixed e)(q:=family e)(d:=e 4)
 (aligned:ArithmeticUniformSweep.aligned e)
 (ih:derives G(prefix(clocked Q Pol)e(app(s 2)(s 3))))
 (event:ArithmeticDevelopedPhysicalCopyRules.firing G X Z P w K Y a D I U V C oh th F T R budget room ctrl p q d kind s r F0 cp mark flag Q Pol)
 (n:=s 1)(ad:=addr n a)
 (node:derives G(reg X Z P w ad(app(app f x)y)label raw0 old W g h))
 (past:track G p(ad 4)raw0 old n(ArithmeticUniformSweepBetaSource.app s)(ArithmeticUniformSweepBetaSource.label s))
 (use:forall J z o,ext G J z->
   derives J(orig(rx z X)(rn z(ad 0))(rn z(ad 1))(app(rn z f)(rn z x))(rn z y)(rn z W)o)->
   located J(rx z X)(rn z Z)(rp z P)(rr z w)(rr z ad)(rr z p)(rr z q)(rr z(grid p))(rn z d)
   (rn z f)(rn z x)(pi(o 0)(o 1))(rn z n)(rn z(s 2))(rn z(s 4))(rn z(r 2))(rn z(r 3))(rn z(r 4))
   (rn z(s 6))(rn z(r 14))(rn z(r 10))(rn z(r 11))(rename_formula z goal)):
 derives G goal.
Proof.
 eapply(ArithmeticDevelopedEnclosingCallerChildren.at_caller G X Z P w K Y a D I U V C oh th F T R budget room ctrl p q d kind s r F0 cp mark flag Q Pol
  f x y W label raw0 old g h goal event node past).
 intros J z o more outer M j v later fits dep et el eu ea parts0.
 eapply(use J z o more outer M j v later fits dep et el eu ea parts0).
 pose(ev:=ArithmeticDevelopedPhysicalCopyRules.later (ArithmeticDevelopedPhysicalCopyRules.later event more) later).
 pose(parent:=ArithmeticDevelopedEnclosingCalleeEdge.registered ev).
 pose(call:=ArithmeticDevelopedEnclosingCalleeEdge.site parent).
 pose(here0:=ArithmeticDevelopedEnclosingCalleeEdge.observers _ parent).
 pose(orig0:=ArithmeticDevelopedEnclosingCalleeEdge.observers _ (ArithmeticDevelopedEnclosingCalleeEdge.registered event)).
 pose proof(more _ orig0)as m1;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in m1.
 pose proof(later _ m1)as m2;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in m2.
 pose(ends:=placed_endpoints M _ _ _ _ _ _ _ _ v call(ArithmeticDevelopedEnclosingCalleeEdge.links parent)m2 parts0 dep et).
 pose proof(more _ ih)as ih1;rewrite ArithmeticInductionSyntax.before_rename,ArithmeticRankedOccurrenceInduction.property_rename,ArithmeticBinaryConstructors.binary_rename in ih1.
 pose proof(later _ ih1)as ih2;rewrite ArithmeticInductionSyntax.before_rename,ArithmeticRankedOccurrenceInduction.property_rename,ArithmeticBinaryConstructors.binary_rename in ih2.
 exact(at_placed M Q Pol(rr j(rr z e))kind(rr j(rr z s))_ v _ (ArithmeticUniformSweep.align_ren _ _ (ArithmeticUniformSweep.align_ren e z aligned))
  call ih2 here0 m2 parts0 dep et el (and_left _ _ _ (and_right _ _ _ ends))).
Qed.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation sz:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation offers:=ArithmeticFusedOccurrenceCopyOffers.offers.
Local Ltac model_field H:=first[exact H|exact(and_left _ _ _ H)|let q:=fresh in pose proof(and_right _ _ _ H)as q;model_field q].

(** The fee in any reading is the second component of the actual binder header. *)
Local Lemma read_fee G S n A B hd fee l r g j
 (read:derives G(read0 S n(lam A B)(bind hd fee l r)g j)):derives G(Eq g fee).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true S _ _ _ _ _);[exact read|].
 intros J f v more bounds data.
 change(derives J(ArithmeticFusedOccurrenceCopySweepCode.side(rn f(S 0))(rn f(S 1))(rn f n)(rn f(lam A B))(rn f(bind hd fee l r))(rn f g)(rn f j)v 0))in data.
 pose proof(and_left _ _ _ (and_right _ _ _ data))as mark;unfold bind in mark;rewrite !ArithmeticCallSyntax.pair_rename in mark.
 exact(symmetry _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ mark))).
Qed.
Definition operator_fields p (v:fs) g:=
 And(read0(pars p)(v 0)(lam(v 7)(v 11))(bind(v 14)(v 15)(v 16)(v 17))g(v 5))
    (sel(p 9)(sz p)(Succ(v 0))Zero(v 11)(v 17)(v 15)).
Local Lemma operator_ren p v g f:rename_formula f(operator_fields p v g)=operator_fields(rr f p)(rr f v)(rn f g).
Proof.
 unfold operator_fields;cbn[rename_formula];rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren,ArithmeticBinaryConstructors.binary_rename,
 ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren;unfold bind;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity.
Qed.
Local Lemma operator_payload G Q Pol p b d v opg h mark flag D g argflag
 (model:derives G(bank p))(ml:derives G(valid(grid p)))(mr:derives G(valid b))(actual:derives G(parts b bet v))
 (asked:derives G(offers Q p(v 0)(app(v 1)(v 2))(tag(v 5)(v 3)(v 4))))
 (room:derives G(Le(v 5)(cap p)))(arg:derives G(rank(pars p)D(v 0)(v 2)(v 4)g argflag))
 (node:derives G(payload(clocked Q Pol)p d(v 0)(v 1)(v 3)opg h(lam(v 7)(v 11))mark flag)):
 derives G(operator_fields p v g).
Proof.
 pose(out:=and_left _ _ _ (and_left _ _ _ node)).
 pose(edge0:=and_right _ _ _ (and_right _ _ _ node)).
 pose(physical:=ArithmeticLiftedPassInvariant.trace_out _ _ _ _ _ _ _ _ _ _ _ edge0).
 pose(same:=ArithmeticLiftedPassFunctionality.agree G(compare(grid p)b) _ _ _ _ _ _ _ (and_intro _ _ _ ml mr)physical(and_left _ _ _ actual)).
 pose(tagged:=and_right _ _ _ same).
 pose(response:=ArithmeticFusedOccurrenceCopyMotive.extract_edge G(ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate Pol)Q)Q
  p(v 0)(v 1)(v 3)opg h(lam(v 7)(v 11))mark flag(and_left _ _ _ (and_left _ _ _ edge0))).
 pose(key:=ArithmeticFusedOccurrenceCopyPrices.read_entry G Q p(v 0)(v 1)(v 2)(v 3)(v 4)g(v 5)D argflag ltac:(model_field model) arg asked).
 pose(reply:=ArithmeticFusedOccurrenceCopyRequests.use G Q true p(v 0)(v 1)(v 3)(lam(v 7)(v 11))mark g(v 5)response
   (ArithmeticRankedCompactRows.field G(pars p)D _ _ _ g argflag 4 arg)room key).
 pose(read:=imp_elim _ _ _ reply (ArithmeticFusedOccurrenceCopyHead.shape_at G true _ (v 7)(v 11)(eq_reflexivity _ _))).
 apply and_intro.
 - exact(ArithmeticFusedOccurrenceCopyInterfaceUse.point G(pars p)_ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ tagged)read).
 - assert(guard:derives G(ArithmeticGuardedStampProgram.guarded(p 10)(sz p)(v 0)(lam(v 7)(v 11))(bind(v 14)(v 15)(v 16)(v 17)))).
   { eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ out))];eqs. }
   exact(and_right _ _ _ (and_right _ _ _ (ArithmeticGuardedStampViews.binder G(sz p)(p 9)(p 10)(v 0)(v 7)(v 11)(v 16)(v 17)(v 14)(v 15)true ltac:(model_field model) guard))).
Qed.

Local Lemma operator_output G Q Pol p b d v opg h D g argflag
 (model:derives G(bank p))(ml:derives G(valid(grid p)))(mr:derives G(valid b))(actual:derives G(parts b bet v))
 (asked:derives G(offers Q p(v 0)(app(v 1)(v 2))(tag(v 5)(v 3)(v 4))))
 (room:derives G(Le(v 5)(cap p)))(arg:derives G(rank(pars p)D(v 0)(v 2)(v 4)g argflag))
 (run:derives G(output(clocked Q Pol)p d(v 0)(v 1)(v 3)opg h(lam(v 7)(v 11)))):
 derives G(operator_fields p v g).
Proof.
 eapply ArithmeticUniformSweepWitness.open_output;[exact run|];intros J f mark flag more node;rewrite operator_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename in node.
 pose proof (more _ model)as model1;rewrite ArithmeticUniformStampObservers.models_ren in model1.
 pose proof(more _ ml)as ml1;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren,(valid_ext _ _ (grid_field p f)) in ml1.
 pose proof(more _ mr)as mr1;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in mr1.
 pose proof(more _ actual)as actual1;rewrite ArithmeticLiftedPassFunctionality.observations_ren in actual1.
 pose proof(more _ asked)as asked1;rewrite ArithmeticFusedOccurrenceCopyOffers.offers_ren,ArithmeticBinaryConstructors.binary_rename in asked1;
  unfold tag in asked1;rewrite !ArithmeticCallSyntax.pair_rename in asked1.
 pose(room1:=more _ room).
 pose proof(more _ arg)as arg1;unfold rank in arg1;rewrite ArithmeticRankedRedexProgram.fact_rename in arg1;
  cbn [pars] in arg1;rewrite ArithmeticUniformStampObservers.rank_ren in arg1.
 exact(operator_payload J Q Pol(rr f p)(rr f b)(rn f d)(rr f v)(rn f opg)(rn f h)mark flag(rn f D)(rn f g)(rn f argflag)
  model1 ml1 mr1 actual1 asked1 ltac:(rewrite <-ArithmeticUniformStampObservers.rank_ren;exact room1)
  arg1 node).
Qed.

(** Replay the left grandchild on the same structural prefix and spend its
    recorded application offer at the grade of the original right child. *)
Theorem at_operator G Q Pol e kind s u (v b:fs) D g flag
 (p:=fixed e)(q:=family e)(d:=e 4)(A:=clocked Q Pol)
 (aligned:ArithmeticUniformSweep.aligned e)(outer:site G A p q d(op kind)s u)
 (ih:derives G(prefix A e(app(s 2)(s 3))))
 (own:derives G(valid(grid p)))(other:derives G(valid b))(steps:derives G(parts b bet v))
 (dep:derives G(Eq(v 0)(s 1)))(term_at:derives G(Eq(app(v 1)(v 2))(s 2)))
 (label_at:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))(real:derives G(obs q(v 0)(v 1)(lam(v 7)(v 11))))
 (arg:derives G(rank(pars p)D(v 0)(v 2)(v 4)g flag)):
 derives G(operator_fields p v g).
Proof.
 assert(smaller:derives G(Le(Succ(v 1))(app(s 2)(s 3)))).
 { eapply ArithmeticOrderDeductions.transitive with(s 2).
   - eapply ArithmeticOrderDeductions.right_equality;[exact term_at|apply ArithmeticBinaryConstructors.first_bound].
   - apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound. }
 eapply(child_request false G Q Pol p q d kind s u v(lam(v 7)(v 11))_ outer dep term_at label_at real).
 intros J f opg h more before scope0 obs0 asked room;rewrite operator_ren.
 pose proof(more _ ih)as prior;rewrite ArithmeticInductionSyntax.before_rename,ArithmeticRankedOccurrenceInduction.property_rename in prior.
 pose proof(replay J A A(rr f e)_ _ _ _ opg h _ (ArithmeticUniformSweep.align_ren e f aligned)prior(more _ smaller)
  (fun _ _ _ _ _ _ _ x=>x)(fun _ _ _ _ _ _ _ _ _ _ _ x=>x)before scope0 obs0)as run.
 pose proof(more _ own)as ml;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren,(valid_ext _ _ (grid_field p f)) in ml.
 pose proof(more _ other)as mr;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in mr.
 pose proof(more _ steps)as actual;rewrite ArithmeticLiftedPassFunctionality.observations_ren in actual.
 pose proof(more _ (and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 outer)))as model;rewrite ArithmeticUniformStampObservers.models_ren in model.
 pose proof(more _ arg)as arg1;unfold rank in arg1;rewrite ArithmeticRankedRedexProgram.fact_rename in arg1;
   cbn [pars] in arg1;rewrite ArithmeticUniformStampObservers.rank_ren in arg1.
 eapply(operator_output J Q Pol(rr f p)(rr f b)(rn f d)(rr f v)opg h(rn f D)(rn f g)(rn f flag)
   model ml mr actual asked room arg1).
 change(derives J(output A(rr f p)(rn f d)(rn f(v 0))(rn f(v 1))(rn f(v 3))opg h(rn f(lam(v 7)(v 11)))))in run;
 rewrite ArithmeticBinaryConstructors.binary_rename in run;exact run.
Qed.

(** Descend through the retained lambda using the fee actually charged
    to the operand. Its annotation and body labels come from the physical
    mark of the earlier operator. *)
Local Lemma retained_guard G p v g a c hd fee al bl
 (model:derives G(bank p))(fields:derives G(operator_fields p v g))
 (term_at:derives G(Eq(v 11)(lam a c)))(label_at:derives G(Eq(v 17)(bind hd fee al bl))):
 derives G(And(Eq g(v 15))(sel(p 9)(sz p)(Succ(Succ(v 0)))(Succ Zero)c bl g)).
Proof.
 pose(price:=read_fee _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ fields)).
 assert(top:derives G(sel(p 9)(sz p)(Succ(v 0))Zero(lam a c)(bind hd fee al bl)g)).
 { eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ fields)];eqs. }
 apply and_intro;[exact price|].
 exact(and_right _ _ _ (ArithmeticSelectedStampViews.binder G(sz p)(p 9)(ArithmeticOffsetShiftEnvelopes.limit(p 1))(p 6)
   (Succ(v 0))Zero a c al bl hd fee g true ltac:(model_field model) top)).
Qed.

Theorem at_guard G Q Pol e kind s u (v b:fs) a c hd fee al bl goal
 (p:=fixed e)(q:=family e)(d:=e 4)(A:=clocked Q Pol)
 (aligned:ArithmeticUniformSweep.aligned e)(outer:site G A p q d(op kind)s u)
 (ih:derives G(prefix A e(app(s 2)(s 3))))
 (own:derives G(valid(grid p)))(other:derives G(valid b))(steps:derives G(parts b bet v))
 (dep:derives G(Eq(v 0)(s 1)))(term_at:derives G(Eq(app(v 1)(v 2))(s 2)))
 (label_at:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))(ends:derives G(er p q v))
 (old_term:derives G(Eq(v 11)(lam a c)))(old_label:derives G(Eq(v 17)(bind hd fee al bl)))
 (use:forall J f g h flag,ext G J f->
  derives J(row(rr f p)(Succ(rn f d))(rn f(v 0))(rn f(v 2))(rn f(v 4))g h)->
  derives J(row(rr f p)(rn f d)(rn f(v 0))(rn f(v 8))(rn f(v 10))g flag)->
  derives J(operator_fields(rr f p)(rr f v)g)->
  derives J(Eq g(rn f(v 15)))->
  derives J(sel(rn f(p 9))(sz(rr f p))(Succ(Succ(rn f(v 0))))(Succ Zero)(rn f c)(rn f bl)g)->
  derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(payment:=at_placed G Q Pol e kind s u v b aligned outer ih own other steps dep term_at label_at
   (and_left _ _ _ (and_right _ _ _ ends))).
 eapply(open_paid G p d(v 0)(v 2)(v 4)(v 8)(v 10)goal payment).
 intros J f g h flag more pre post.
 pose proof(more _ ih)as prior;rewrite ArithmeticInductionSyntax.before_rename,ArithmeticRankedOccurrenceInduction.property_rename,ArithmeticBinaryConstructors.binary_rename in prior.
 pose proof(more _ own)as ml;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren,(valid_ext _ _ (grid_field p f)) in ml.
 pose proof(more _ other)as mr;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in mr.
 pose proof(more _ steps)as actual;rewrite ArithmeticLiftedPassFunctionality.observations_ren in actual.
 pose proof(more _ term_at)as term1;cbn[rename_formula]in term1;rewrite ArithmeticBinaryConstructors.binary_rename in term1.
 pose proof(more _ label_at)as mark1;cbn[rename_formula]in mark1;unfold tag in mark1;rewrite !ArithmeticCallSyntax.pair_rename in mark1.
 pose proof(more _ (and_left _ _ _ ends))as raw_op;rewrite ArithmeticParallelPassObservation.obs_rename,ArithmeticBinaryConstructors.binary_rename in raw_op.
 pose(site1:=ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ more outer).
 pose(fields:=at_operator J Q Pol(rr f e)kind(rr f s)(rn f u)(rr f v)(rr f b)(Succ(rn f d))g h
   (ArithmeticUniformSweep.align_ren e f aligned)site1 prior ml mr actual(more _ dep)term1 mark1 raw_op(and_left _ _ _ pre)).
 pose proof(more _ old_term)as body;cbn[rename_formula]in body;rewrite ArithmeticBinaryConstructors.binary_rename in body.
 pose proof(more _ old_label)as lab;cbn[rename_formula]in lab;unfold bind in lab;rewrite !ArithmeticCallSyntax.pair_rename in lab.
 pose(selected:=retained_guard J(rr f p)(rr f v)g(rn f a)(rn f c)(rn f hd)(rn f fee)(rn f al)(rn f bl)
  (and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 site1))fields body lab).
 exact(use J f g h flag more pre post fields(and_left _ _ _ selected)(and_right _ _ _ selected)).
Qed.

(** A physical operand which returned a lambda has a read at the two prices
    recorded in its own rank row. This also covers a non-lambda input. *)
Theorem at_function_operand G p d n x l g flag A B goal
 (model:derives G(bank p))(post:derives G(row p d n x l g flag))(value:derives G(Eq x(lam A B)))
 (use:forall J f fee body a b,ext G J f->
  derives J(Eq(rn f l)(bind(rn f g)fee a b))->
  derives J(read0(pars(rr f p))(rn f n)(rn f x)(rn f l)fee body)->
  derives J(And(Le(Succ fee)(rn f g))(Le body(rn f g)))->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 pose(lambda:=ArithmeticUniformLambdaView.move G p d d n n x(lam A B)l g flag(eq_reflexivity _ _)(eq_reflexivity _ _)value post).
 eapply(ArithmeticUniformLambdaView.observe G p d n A B l g flag goal model lambda).
 intros J f a b ag body fee ah bh more view.
 pose proof(more _ value)as eqt;cbn[rename_formula]in eqt;rewrite ArithmeticBinaryConstructors.binary_rename in eqt.
 pose proof(more _ post)as row1;rewrite ArithmeticUniformStampObservers.row_ren in row1.
 pose(ann:=and_left _ _ _ (and_right _ _ _ view)).
 pose(bd:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ view))).
 apply(use J f fee body a b more(and_left _ _ _ view)).
 - exact(ArithmeticFusedOccurrenceCopyInterface.from_rows J(pars(rr f p))(rn f d)(rn f n)(rn f x)(rn f l)(rn f g)(rn f flag)(rn f A)(rn f B)a b fee body ag ah bh
   eqt(and_left _ _ _ view)(and_left _ _ _ row1)(and_left _ _ _ ann)(and_left _ _ _ bd)).
 - exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ view)))).
Qed.

Local Abbreviation kept:=ArithmeticDevelopedEnclosingBodyOrigin.retained.
Local Lemma kept_later G p x e t l A B hd fee L H a c z al bl J f
 (more:ext G J f)(packet:derives G(kept(grid p)x e t l A B hd fee L H a c z al bl)):
 derives J(kept(grid(rr f p))(rn f x)(rn f e)(rn f t)(rn f l)(rn f A)(rn f B)(rn f hd)(rn f fee)
   (rn f L)(rn f H)(rn f a)(rn f c)(rn f z)(rn f al)(rn f bl)).
Proof.
 pose proof(more _ packet)as pack;unfold kept,bind in pack;cbn[rename_formula]in pack.
 rewrite ArithmeticFusedRetainedLambda.fields_ren,!ArithmeticStampCopyProgram.copied_rename in pack.
 unfold ArithmeticRankedRedexProgram.binder_stamp in pack;rewrite !ArithmeticCallSyntax.pair_rename in pack.
 cbn[grid]in pack|-*;rewrite !ArithmeticLiftedPassStorage.bound_ren in pack;exact pack.
Qed.

(** Supply both the swept rank and the matching guard at the actual retained
    firing. The remaining price-dependent input is a read of the old body. *)
Theorem at_retained_read G X Z P w K Y addr D I U V C oh th F T R budget room ctrl e kind s r F0 cp mark hf Q Pol
 (v:fs) a c z al bl S N i j
 (p:=fixed e)(q:=family e)(d:=e 4)
 (aligned:ArithmeticUniformSweep.aligned e)
 (ih:derives G(prefix(clocked Q Pol)e(app(s 2)(s 3))))
 (event:ArithmeticDevelopedPhysicalCopyRules.firing G X Z P w K Y addr D I U V C oh th F T R budget room ctrl p q d kind s r F0 cp mark hf Q Pol)
 (steps:derives G(parts(grid p)bet v))
 (dep:derives G(Eq(v 0)(s 1)))(term_at:derives G(Eq(app(v 1)(v 2))(s 2)))
 (label_at:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))
 (packet:derives G(kept(grid p)(v 8)(v 10)(v 11)(v 17)(r 2)(r 3)(s 6)(r 14)(r 10)(r 11)a c z al bl))
 (rank_model:derives G(ArithmeticRankedRedexCases.model_at S))(prior:derives G(read0 S N c bl i j)):
 derives G(read0(pars p)(s 1)(r 9)mark i j).
Proof.
 pose(parent:=ArithmeticDevelopedEnclosingCalleeEdge.registered event).
 pose(outer:=ArithmeticDevelopedEnclosingCalleeEdge.site parent).
 pose(own:=ArithmeticDevelopedEnclosingCalleeEdge.observers G parent).
 pose(ends:=placed_endpoints G _ p q d kind s r(grid p)v outer(ArithmeticDevelopedEnclosingCalleeEdge.links parent)own steps dep term_at).
 eapply(at_guard G Q Pol e kind s(r 9)v(grid p)a c(s 6)(r 14)al bl _ aligned outer ih own own steps dep term_at label_at ends
  (and_left _ _ _ (and_left _ _ _ packet))(and_left _ _ _ (and_right _ _ _ packet))).
 intros J f g h flag more pre post fields price guard;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose(ev:=ArithmeticDevelopedPhysicalCopyRules.later event more).
 pose(newparent:=ArithmeticDevelopedEnclosingCalleeEdge.registered ev).
 pose proof(more _ ends)as ends1;unfold er,scope in ends1;cbn[rename_formula]in ends1;
  rewrite !ArithmeticParallelPassObservation.obs_rename,ArithmeticBinaryConstructors.binary_rename,!ArithmeticCheckerFacts.fact_rename in ends1.
 pose(pack:=kept_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ more packet).
 pose proof(more _ prior)as read1;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in read1.
 pose(dep1:=more _ dep).
 assert(arg:derives J(row(rr f p)(rn f d)(rn f(s 1))(rn f(v 8))(rn f(v 10))g flag)).
 {eapply move_row;[apply eq_reflexivity|exact dep1|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact post]. }
 eapply(ArithmeticDevelopedEnclosingCallerChildren.retained_read J newparent(rr f v)(rn f a)(rn f c)(rn f z)(rn f al)(rn f bl)
  (rn f d)g flag(rr f S)(rn f N)(rn f i)(rn f j)dep1 ends1 pack(and_left _ _ _ arg)).
 - eapply ArithmeticFactTransport.transport;[|exact guard];repeat first[split|apply eq_reflexivity|apply successor;apply successor;exact dep1|exact tt].
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more rank_model).
 - exact read1.
Qed.

Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Lemma output_read G Q Pol p b d n t l g h u a i j
 (own:derives G(valid(grid p)))(other:derives G(valid b))(physical:derives G(seen b n t l u a))
 (run:derives G(output(clocked Q Pol)p d n t l g h u))
 (query:derives G(key Q true p n t l i j))(bound_i:derives G(Le i(cap p)))(bound_j:derives G(Le j(cap p)))
 (function:derives G(shape true u)):derives G(read0(pars p)n u a i j).
Proof.
 eapply ArithmeticUniformSweepWitness.open_output;[exact run|];intros J f mark flag more node;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose proof(more _ own)as ml;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren,(valid_ext _ _ (grid_field p f)) in ml.
 pose proof(more _ other)as mr;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in mr.
 pose proof(more _ physical)as actual;rewrite ArithmeticLiftedPassFunctionality.seen_ren in actual.
 pose(edge0:=and_right _ _ _ (and_right _ _ _ node)).
 pose(tr:=ArithmeticLiftedPassInvariant.trace_out _ _ _ _ _ _ _ _ _ _ _ edge0).
 pose(same:=ArithmeticLiftedPassFunctionality.agree J(compare(grid(rr f p))(rr f b)) _ _ _ _ _ _ _ (and_intro _ _ _ ml mr)tr actual).
 pose(response:=ArithmeticFusedOccurrenceCopyMotive.extract_edge J(ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate Pol)Q)Q
  (rr f p)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h)(rn f u)mark flag(and_left _ _ _ (and_left _ _ _ edge0))).
 pose proof(more _ query)as query1;unfold key in query1;rewrite ArithmeticRankedOccurrenceInduction.test_rename in query1.
 pose proof(more _ function)as shape1;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in shape1.
 pose(reply:=ArithmeticFusedOccurrenceCopyRequests.use J Q true(rr f p)(rn f n)(rn f t)(rn f l)(rn f u)mark(rn f i)(rn f j)response
  ltac:(rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(more _ bound_i))
  ltac:(rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(more _ bound_j))query1).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.point J(pars(rr f p))_ _ _ _ _ _ _ (eq_reflexivity _ _)
  (symmetry _ _ _ (and_right _ _ _ same))(imp_elim _ _ _ reply shape1)).
Qed.

(** A query on the original right child buys exactly those two prices on
    its physically recorded lambda output, even when the input reduced. *)
Theorem at_operand G Q Pol e kind s u (v b:fs) i j
 (p:=fixed e)(q:=family e)(d:=e 4)(A:=clocked Q Pol)
 (aligned:ArithmeticUniformSweep.aligned e)(outer:site G A p q d(op kind)s u)
 (ih:derives G(prefix A e(app(s 2)(s 3))))
 (own:derives G(valid(grid p)))(other:derives G(valid b))(steps:derives G(parts b bet v))
 (dep:derives G(Eq(v 0)(s 1)))(term_at:derives G(Eq(app(v 1)(v 2))(s 2)))
 (label_at:derives G(Eq(tag(v 5)(v 3)(v 4))(s 4)))(real:derives G(obs q(v 0)(v 2)(v 8)))
 (query:derives G(key Q true p(v 0)(v 2)(v 4)i j))(bound_i:derives G(Le i(cap p)))(bound_j:derives G(Le j(cap p)))
 (function:derives G(shape true(v 8))):derives G(read0(pars p)(v 0)(v 8)(v 10)i j).
Proof.
 assert(smaller:derives G(Le(Succ(v 2))(app(s 2)(s 3)))).
 { eapply ArithmeticOrderDeductions.transitive with(s 2).
   - eapply ArithmeticOrderDeductions.right_equality;[exact term_at|apply ArithmeticBinaryConstructors.second_bound].
   - apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound. }
 eapply(at_reachable G Q Pol p q d kind s u v _ outer dep term_at label_at real).
 intros J f g h more pre scope0 obs0;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose proof(more _ ih)as prior;rewrite ArithmeticInductionSyntax.before_rename,ArithmeticRankedOccurrenceInduction.property_rename in prior.
 pose(run:=replay J A A(rr f e)_ _ _ _ g h _ (ArithmeticUniformSweep.align_ren e f aligned)prior(more _ smaller)
   (fun _ _ _ _ _ _ _ x=>x)(fun _ _ _ _ _ _ _ _ _ _ _ x=>x)pre scope0 obs0).
 pose proof(more _ own)as ml;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren,(valid_ext _ _ (grid_field p f)) in ml.
 pose proof(more _ other)as mr;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in mr.
 pose proof(more _ steps)as actual;rewrite ArithmeticLiftedPassFunctionality.observations_ren in actual.
 pose proof(more _ query)as query1;unfold key in query1;rewrite ArithmeticRankedOccurrenceInduction.test_rename in query1.
 pose proof(more _ function)as shape1;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in shape1.
 exact(output_read J Q Pol(rr f p)(rr f b)(rn f d)(rn f(v 0))(rn f(v 2))(rn f(v 4))g h(rn f(v 8))(rn f(v 10))(rn f i)(rn f j)
   ml mr(and_left _ _ _ (and_right _ _ _ actual))run query1
   ltac:(rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(more _ bound_i))
   ltac:(rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(more _ bound_j))shape1).
Qed.

End ArithmeticDevelopedEnclosingSweptRank.
Print Assumptions ArithmeticDevelopedEnclosingSweptRank.at_reachable.
Print Assumptions ArithmeticDevelopedEnclosingSweptRank.at_child_output.
Print Assumptions ArithmeticDevelopedEnclosingSweptRank.at_placed.
Print Assumptions ArithmeticDevelopedEnclosingSweptRank.at_monitored.
Print Assumptions ArithmeticDevelopedEnclosingSweptRank.at_caller.
Print Assumptions ArithmeticDevelopedEnclosingSweptRank.at_operator.
Print Assumptions ArithmeticDevelopedEnclosingSweptRank.at_guard.
Print Assumptions ArithmeticDevelopedEnclosingSweptRank.at_function_operand.
Print Assumptions ArithmeticDevelopedEnclosingSweptRank.at_retained_read.
Print Assumptions ArithmeticDevelopedEnclosingSweptRank.at_operand.
