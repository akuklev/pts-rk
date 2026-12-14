(** Follow the selected right operand of a returned application through an
    actual beta replacement and an intervening retained application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
  ArithmeticClauseAssignments ArithmeticClauseFormula ArithmeticFiniteComprehension
  ArithmeticFiniteSetActions ArithmeticFusedOccurrenceCopyTreeLive ArithmeticSubstitutionNodeView
  ArithmeticDevelopedOffsetContractum ArithmeticDevelopedOffsetFrame ArithmeticFusedPathClosure
  ArithmeticQuantifierBlocks ArithmeticDevelopedPrefixedSpineFrame ArithmeticLiftedPassFunctionality
  ArithmeticLiftedPassAgreementEffects ArithmeticDevelopedIndexedOrigin
  ArithmeticBoundedQuantifierBlocks ArithmeticDevelopedOffsetInduction EAProofTactics
  ArithmeticSelectedStampViews ArithmeticSelectedStampProgram ArithmeticOffsetShiftEnvelopes
  ArithmeticDevelopedEnclosingRetainedLift ArithmeticDevelopedRegisteredLeaf
  ArithmeticOffsetSubstitutionSetup ArithmeticUniformSweepBeta StructuralCodes
  ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
  ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
  ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticPairDeductions
  ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticSourceModelWitnesses
  ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticInductionSyntax
  ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticRankedCompactRows
  ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
  ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery
  ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyRequests
  ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyBetaEdge
  ArithmeticFusedOccurrenceCopyChoice ArithmeticStampCopyCases ArithmeticStampCopyViews
  ArithmeticDevelopedKeepRight ArithmeticLiftedPassCases ArithmeticLiftedPassRows
  ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource
  ArithmeticUniformContractumSupply ArithmeticUniformSweepSite ArithmeticUniformSweepInduction
  ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyPolicy
  ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse
  ArithmeticDevelopedQueryPath ArithmeticDevelopedObservedNode ArithmeticDevelopedKeptFiring
  ArithmeticDevelopedPrefixSweep ArithmeticDevelopedSelectedBody ArithmeticDevelopedLambdaFlow
  ArithmeticFusedOccurrenceCopyHead ArithmeticUniformSweepChildren ArithmeticLiftedPassStorage
  ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticLiftedPassEdges
  ArithmeticFusedSelectedIndexedLookup ArithmeticDevelopedIssuedSource
  ArithmeticDevelopedRegisteredChildren ArithmeticFusedSelectedOperandLookup
  ArithmeticDevelopedFilteredDeadline ArithmeticDevelopedUnchangedDepth
  ArithmeticMaximumFunctionality ArithmeticFusedSelectedIndexedTable ArithmeticAdditionCancellation
  ArithmeticDevelopedOffsetApplication ArithmeticDevelopedOffsetPrefix
  ArithmeticDevelopedPathInvariant ArithmeticFusedOccurrenceCopyMotive
  ArithmeticFusedOccurrenceCopyTree ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource
  ArithmeticLiftedPassInvariant ArithmeticRankedLookupInterfaces ArithmeticSelectedStampWitness
  ArithmeticStampCopyProgram ArithmeticTreeCodes ArithmeticUniformSweepStep
  ArithmeticUniformSweepStructural ArithmeticUniformSweepWitness.
Module ArithmeticDevelopedBetaCrossing.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation vertex:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation leftmark:=ArithmeticUniformSweepBetaSource.label. Local Abbreviation appl:=ArithmeticUniformSweepBetaSource.app.
Local Abbreviation par:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation bank:=ArithmeticUniformStampObservers.models. Local Abbreviation level:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation request:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation shape:=(ArithmeticFusedOccurrenceCopyHead.shape true). Local Abbreviation edge:=ArithmeticLiftedPassRows.edge.
Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span. Local Abbreviation disp:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation box:=ArithmeticFusedOccurrenceCopyBetaEdge.tables. Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation packet:=ArithmeticLiftedPassCases.observations. Local Abbreviation keep:=ArithmeticLiftedPassProgram.Keep.
Local Abbreviation bds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation now:=ArithmeticDevelopedObservedNode.now.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Local Ltac moved ext z lemma0:=let a:=fresh in pose proof(ext _ z)as a;rewrite lemma0 in a;exact a.

(** Invert the actual copy. The old body mark is arbitrary; both right
    coordinates come from the selected child of this substitution. *)
Theorem selected_address G p k u a t l F X g L B f x
 (model:derives G(cm p))(body:derives G(Eq t(app f x)))
 (physical:derives G(move p k u a t l(app F X)(tag g L B)))(chosen:derives G(pick p k x)):
 derives G(And(Eq X u)(Eq B a)).
Proof.
 assert(stamp:derives G(ArithmeticStampCopyProgram.copied(p 3)(p 2)a k(app f x)l(tag g L B)))by
 (eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ physical)];eqs).
 eapply(ArithmeticStampCopyCases.invert G(ArithmeticStampCopyViews.parameters(p 2)(p 3)(p 1)(p 0)));[exact(and_right _ _ _ model)|exact stamp|].
 intros J h more kind s ea ek et el er _ data;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 destruct kind as [|[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 unfold tag in er;rewrite !ArithmeticCallSyntax.pair_rename in er.
 pose(rate:=ArithmeticPairDeductions.first _ _ _ _ _ er).
 assert(old:derives J(Eq(rn h l)(tag(rn h g)(s 5)(s 6))))by(eapply transitivity;[apply symmetry;exact el|apply ArithmeticCallCongruence.pair_equal;[exact rate|apply eq_reflexivity]]).
 pose proof(more _ body)as src;cbn[rename_formula]in src;rewrite ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(more _ physical)as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticBinaryConstructors.binary_rename in cp;unfold tag in cp;rewrite !ArithmeticCallSyntax.pair_rename in cp.
 pose proof(more _ model)as mdl;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mdl.
 assert(named:derives J(move(rr h p)(rn h k)(rn h u)(rn h a)(app(rn h f)(rn h x))(tag(rn h g)(s 5)(s 6))(app(rn h F)(rn h X))(tag(rn h g)(rn h L)(rn h B)))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ cp)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ cp)]];eqs. }
 pose(right:=and_right _ _ _ (and_right _ _ _ (ArithmeticOccurrenceCopyDescent.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mdl named))).
 eapply ArithmeticFusedOccurrenceCopyBetaEdge.selected;[exact mdl|exact right|moved more chosen ArithmeticFusedOccurrenceCopyChoice.picked_ren].
Qed.

Local Lemma change_shape G t u (same:derives G(Eq t u))(h:derives G(shape t)):derives G(shape u).
Proof. eapply(ArithmeticDevelopedRegisteredLeaf.split_head G true t _ h);intros J f a b more src.
 rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren;eapply ArithmeticFusedOccurrenceCopyHead.shape_at.
 eapply transitivity;[apply symmetry;exact(more _ same)|exact src].
Qed.
Local Lemma change_key G Q p n t a m u b i j (en:derives G(Eq n m))(et:derives G(Eq t u))(el:derives G(Eq a b))
 (h:derives G(key Q true p n t a i j)):derives G(key Q true p m u b i j).
Proof. eapply(ArithmeticUniformSweepInduction.move _ Q p Zero n t a i j Zero m u b i j);first[apply eq_reflexivity|assumption]. Qed.

Local Lemma sweep_span G grant p n t l u a i j (src:bds G p n t l)(post:derives G(now p n u a))
 (step:derives G(edge p n t l u a))(ask:derives G(key(request grant)true p n t l i j)):derives G(span grant p n u a i j).
Proof.
 destruct src as [[bn bt]bl].
 destruct(ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ post)as [[_ bu]ba].
 pose(s:=fun k=>nth k [n;t;l;Zero;u;a;Zero] Zero).
 eapply(ArithmeticFusedOccurrenceCopyQuerySpan.pass G grant p i j s).
 - intros k hk;unfold s;do 7(destruct k as [|k];[first[assumption|apply zero]|]);lia.
 - exact step.
 - exact post.
 - exact(ArithmeticFusedOccurrenceCopyShiftQuery.extract _ _ _ _ _ _ _ _ bn bt bl ask).
Qed.

Local Lemma paid_step G grant p n t l u a i j (src:bds G p n t l)(post:derives G(now p n u a))
 (step:derives G(edge p n t l u a))(pay:derives G(ArithmeticFusedOccurrenceCopyMotive.answers(request grant)p n t l u a))
 (bi:derives G(Le i(level p)))(bj:derives G(Le j(level p)))(ask:derives G(key(request grant)true p n t l i j)):
 derives G(key(request grant)true p n u a i j).
Proof.
 pose(travel:=sweep_span _ _ _ _ _ _ _ _ _ _ src post step ask).
 pose(out:=ArithmeticFusedOccurrenceCopyRequests.use _ _ _ _ _ _ _ _ _ _ _ pay bi bj ask).
 eapply or_elim;[exact(classical G(shape u))|apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;eapply imp_elim;[apply under;exact out|apply here]|].
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply ArithmeticFusedOccurrenceCopyShiftQuery.enter,under;exact travel|apply here].
Qed.
Local Abbreviation grant:=(ArithmeticDevelopedFilteredDeadline.grant ArithmeticFusedSelectedOperandLookup.motive).
Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation table:=ArithmeticFusedSelectedIndexedTable.book.
Local Abbreviation cell:=ArithmeticFusedSelectedQuery.cell. Local Abbreviation store:=ArithmeticFusedSelectedQuery.store.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation pi:=(binary TPi). Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation form:=ArithmeticRankedLookupInterfaces.grades.
Local Lemma child_cell G X Z P w p z x l u m W g h A B ca i cb j book
 (addr:derives G(Eq(p 29)book))(width:derives G(Eq(p 30)(cap X w)))(booked:derives G(table X Z P w book))
 (child:derives G(reg X Z P w z x l u m W g h))(same:derives G(Eq W(pi A B)))
 (grades:derives G(form(obs X)(z 0)(z 1)A B ca i cb j)):
 derives G(cell p Zero(z 4)u m i j).
Proof.
 pose(signed:=and_left _ _ _ (and_right _ _ _ child)).
 pose(typed:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ child))).
 pose(last:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child))).
 pose(p0:=store p book(cap X w)).
 pose(saved:=ArithmeticFusedSelectedIndexedLookup.at_node G X Z P w p0 (z 0)(z 1)(z 2)(z 3)(z 4)(z 5)x l u m A B ca i cb j booked eq_refl
  (and_left _ _ _ child) ltac:(eapply ArithmeticFactTransport.transport;[|exact signed];eqs)
  ltac:(eapply ArithmeticFactTransport.transport;[|exact typed];eqs) grades (and_left _ _ _ last)(and_right _ _ _ last)).
 exact(ArithmeticDevelopedIssuedSource.transferred G p0 (p 29)(p 30)Zero(z 4)u m i j(symmetry _ _ _ addr)(symmetry _ _ _ width)saved).
Qed.

(** At an arbitrary original cutoff, a lambda head survives every offset.
    On the other arm the same offset path transports the indexed query span. *)
Local Definition ticket:=ArithmeticRankedOccurrenceInduction.Motive
 (fun p _ n t l i j=>Or(shape t)(span grant p n t l i j))
 (fun _ _ _ _ _ _ _=>ltac:(apply bounded_or;[apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_eq|apply ArithmeticFusedOccurrenceCopyQuerySpan.span_bounded]))
 (fun p q _ n t l i j match0=>ltac:(cbn beta;rewrite(ArithmeticFusedOccurrenceCopyQuerySpan.span_ext grant p q n t l i j match0);reflexivity))
 (fun _ _ _ _ _ _ _ _=>ltac:(cbn beta;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren,ArithmeticFusedOccurrenceCopyQuerySpan.span_ren;reflexivity))
 (fun _ _ _ _ _ _ _ _=>ltac:(cbn beta;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_sub,ArithmeticFusedOccurrenceCopyQuerySpan.span_sub;reflexivity)).
Local Lemma offset_ticket G p s i j (fit:ArithmeticDevelopedQueryPath.room G p s)
 (shifted:derives G(ArithmeticDevelopedQueryPath.shift p s))
 (prior:derives G(Or(shape(s 1))(span grant p(s 0)(s 1)(s 2)i j))):
 derives G(Or(shape(s 4))(span grant p(s 3)(s 4)(s 2)i j)).
Proof.
 pose(edge0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ shifted))).
 eapply or_elim;[exact prior|apply or_left;eapply ArithmeticDevelopedIndexedOrigin.offset_lambda;[apply under;exact edge0|apply here]|].
 apply or_right;eapply(ArithmeticFusedOccurrenceCopyQuerySpan.step _ grant p i j s);[intros k h;apply under;exact(fit k h)|
 apply under;exact(and_left _ _ _ shifted)|apply under;exact edge0|apply under;exact(and_left _ _ _ (and_right _ _ _ shifted))|
 apply under;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ shifted)))|apply here].
Qed.
Theorem at_original_row G X Z P w p z x l u m W g h n t a A B ca i cb j book
 (addr:derives G(Eq(p 29)book))(width:derives G(Eq(p 30)(cap X w)))(booked:derives G(table X Z P w book))
 (child:derives G(reg X Z P w z x l u m W g h))(path:track G p(z 4)u m n t a)
 (same:derives G(Eq W(pi A B)))(prices:derives G(form(obs X)(z 0)(z 1)A B ca i cb j))(neutral:derives G(Not(shape t))):
 derives G(key(request grant)true p n t a i j).
Proof.
 pose(cell0:=child_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ addr width booked child same prices).
 destruct path as [[src dst0]steps].
 assert(seed:derives G(Or(shape u)(span grant p(z 4)u m i j))).
 { eapply or_elim;[exact(classical G(shape u))|apply or_left,here|apply or_right].
   destruct src as [[bn bt]bl].
   eapply ArithmeticFusedOccurrenceCopyQuerySpan.seed;[apply under;exact bn|apply under;exact bt|apply under;exact bl|].
   apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply or_left,or_left,or_left,under;exact cell0|apply here]. }
 pose(walk:=ArithmeticDevelopedOffsetInduction.along G ticket p i j (z 4)u m n t a src dst0 steps seed).
 assert(finish:derives G(Or(shape t)(span grant p n t a i j))).
 {apply walk;intros J f m0 K h0 s ext fit shift0 before;eapply offset_ticket;[exact fit|exact shift0|exact before]. }
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply ArithmeticFusedOccurrenceCopyShiftQuery.enter|exact neutral].
 eapply or_elim;[exact finish|apply false_elim;eapply imp_elim;[apply under;exact neutral|apply here]|apply here].
Qed.
Local Abbreviation offsets:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation result_rows:=ArithmeticUniformSweepSite.results.
Local Abbreviation appnode:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation regular:=ArithmeticUniformSweepStructural.frame.
Local Abbreviation rows:=ArithmeticUniformStampObservers.row.

Local Lemma row_bounds G p d n t l g h (row0:derives G(rows p d n t l g h)):bds G p n t l.
Proof. apply ArithmeticDevelopedKeptFiring.observed_bounds.
 eapply ArithmeticDevelopedObservedNode.at_entry;exact(and_left _ _ _ row0).
Qed.
Local Definition placement n t l m u a:=And(Eq n m)(And(Eq t u)(Eq l a)).
(** The retained transition preserves binder depth. Monotonicity forces
    both adjoining offset prefixes to have zero displacement at a locked root. *)
Lemma two_offsets G p n v b k f l y a m u c
 (src:bds G p n v b)(mid:bds G p k f l)(post:bds G p k y a)(dst:bds G p m u c)
 (before:derives G(offsets p(vertex n v b)(vertex k f l)))
 (after0:derives G(offsets p(vertex k y a)(vertex m u c)))(root:derives G(Le m n)):
 derives G(And(placement n v b k f l)(placement k y a m u c)).
Proof.
 pose(first:=ArithmeticDevelopedUnchangedDepth.along _ _ _ _ _ _ _ _ src mid before).
 pose(last:=ArithmeticDevelopedUnchangedDepth.along _ _ _ _ _ _ _ _ post dst after0).
 pose(kn:=ArithmeticMaximumFunctionality.antisymmetric G k n
     (transitive _ _ _ _ (and_left _ _ _ last)root)(and_left _ _ _ first)).
 pose(mk:=ArithmeticMaximumFunctionality.antisymmetric G m k
     (transitive _ _ _ _ root(and_left _ _ _ first))(and_left _ _ _ last)).
 pose(e1:=imp_elim _ _ _ (and_right _ _ _ first)kn).
 pose(e2:=imp_elim _ _ _ (and_right _ _ _ last)mk).
 apply and_intro;[apply and_intro;[apply symmetry;exact kn|apply and_intro;apply symmetry;first[exact(and_left _ _ _ e1)|exact(and_right _ _ _ e1)]]|
 apply and_intro;[apply symmetry;exact mk|apply and_intro;apply symmetry;first[exact(and_left _ _ _ e2)|exact(and_right _ _ _ e2)]]].
Qed.

(** The right payload passed to the real retained-application constructor
    provides its output row, marked pass and price response together. *)
Lemma paid_right G Q pol p d old (s:fs) F X L B H flag i j
 (src:bds G p(s 1)(s 3)(s 5))(bi:derives G(Le i(level p)))(bj:derives G(Le j(level p)))
 (pay:derives G(result_rows(disp(request Q)pol)p d(appnode old)s F X L B H flag))
 (ask:derives G(key(request Q)true p(s 1)(s 3)(s 5)i j)):
 derives G(key(request Q)true p(s 1)X B i j).
Proof.
 pose(right:=and_right _ _ _ pay).
 pose(trace:=and_right _ _ _ (and_right _ _ _ right)).
 eapply paid_step;[exact src|eapply ArithmeticDevelopedObservedNode.at_entry;exact(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ right)))|
 eapply ArithmeticLiftedPassInvariant.trace_out;exact trace|
 eapply ArithmeticFusedOccurrenceCopyMotive.extract_edge;exact(and_left _ _ _ (and_left _ _ _ trace))|exact bi|exact bj|exact ask].
Qed.

Definition right_readings (p s r:fs) a i j:=And(rd(par p)(s 1)(s 3)(s 5)i j)
 (And(rd(par p)(s 1)(r 6)(r 7)i j)(rd(par p)(s 1)(r 9)a i j)).
Section Reachable.
Context (G:list formula)(p q:fs)(pol:ArithmeticRankedOccurrenceInduction.motive)
 (d:term)(old:bool)(s r:fs)(P:ArithmeticOffsetSubstitutionSetup.parameters)(C a h:term)
 (dk:term)(ok:bool)(sk:fs)(F X L B H flag:term)
 (d1:term)(old1:bool)(s1 r1:fs)(P1:ArithmeticOffsetSubstitutionSetup.parameters)(C1 a1 h1:term)
 (f child i j:term)(Q:=request grant)(policy:=disp Q pol)
 (first:frame G p old s d r P)(cp:derives G(cert(worker p s r d)C a h))
 (first_post:derives G(ArithmeticUniformSweepBeta.post p s r d a h))
 (first_children:derives G(call policy p d old s r))
 (body:derives G(Eq(r 3)(app f child)))(hit:derives G(pick(box p s r d C)Zero child))
 (kept:regular G p false ok sk dk F X L B H flag)
 (paid:derives G(result_rows policy p dk(appnode ok)sk F X L B H flag))
 (second_site:ArithmeticUniformSweepSite.site G policy p q d1(appnode old1)s1(r1 9))
 (second:frame G p old1 s1 d1 r1 P1)(cp1:derives G(cert(worker p s1 r1 d1)C1 a1 h1))
 (last_children:derives G(call policy p d1 old1 s1 r1))
 (pre:derives G(offsets p(vertex(s 1)(r 9)a)(vertex(sk 1)(appl sk)(leftmark sk))))
 (post:derives G(offsets p(vertex(sk 1)(app F X)(tag(sk 10)L B))(vertex(s1 1)(appl s1)(leftmark s1))))
 (root:derives G(Le(s1 1)(s 1)))(bi:derives G(Le i(level p)))(bj:derives G(Le j(level p))).
Local Definition boundary:derives G(And(placement(s 1)(r 9)a(sk 1)(appl sk)(leftmark sk))
                 (placement(sk 1)(app F X)(tag(sk 10)L B)(s1 1)(appl s1)(leftmark s1))).
Proof.
 eapply two_offsets;[eapply row_bounds;exact(and_left _ _ _ first_post)|
 eapply row_bounds;exact(ArithmeticUniformSweepStructural.prev _ _ _ _ _ _ _ _ _ _ _ _ kept)|
 eapply row_bounds;exact(ArithmeticUniformSweepStructural.parent_row _ _ _ _ _ _ _ _ _ _ _ _ kept)|
 eapply row_bounds;exact(ArithmeticUniformSweepSite.parent second_site)|exact pre|exact post|exact root].
Qed.
Local Definition installed:derives G(And(Eq(sk 3)(r 6))(Eq(sk 5)(r 7))).
Proof.
 pose(actual:=ArithmeticFusedOccurrenceCopyBetaEdge.inner G p d old s r P C a h first cp).
 pose(pos:=and_left _ _ _ boundary).
 pose(value:=and_left _ _ _ (and_right _ _ _ pos));pose(mark:=and_right _ _ _ (and_right _ _ _ pos)).
 eapply(selected_address G (box p s r d C) Zero (r 6)(r 7)(r 3)(r 11)(sk 2)(sk 3)(sk 10)(sk 4)(sk 5)f child);[exact(and_left _ _ _ actual)|exact body| |exact hit].
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ actual))]|
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ actual))]];eqs.
Qed.
Local Definition later_right:derives G(And(Eq X(s1 3))(Eq B(s1 5))).
Proof.
 pose(pos:=and_right _ _ _ boundary);apply and_intro;
 [exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ pos)))|
 exact(ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ pos))))].
Qed.
Local Lemma after_keep (input:derives G(key Q true p(sk 1)(sk 3)(sk 5)i j)):
 derives G(key Q true p(s1 1)(s1 3)(s1 5)i j).
Proof.
 pose(fit:=ArithmeticDevelopedPrefixSweep.right_bounds G p(sk 1)(sk 2)(sk 3)(sk 10)(sk 4)(sk 5)
   (row_bounds _ _ _ _ _ _ _ _ (ArithmeticUniformSweepStructural.prev _ _ _ _ _ _ _ _ _ _ _ _ kept))).
 pose(carried:=paid_right G grant pol p dk ok sk F X L B H flag i j fit bi bj paid input).
 eapply change_key;[exact(and_left _ _ _ (and_right _ _ _ boundary))|exact(and_left _ _ _ later_right)|exact(and_right _ _ _ later_right)|exact carried].
Qed.
(** The paid key lands at the next physical right input for every shape of
    either swept right child. The only source price is the one issued earlier. *)
Theorem at_next_child (source:bds G p(s 1)(s 3)(s 5))(issued:derives G(key Q true p(s 1)(s 3)(s 5)i j)):
 derives G(key Q true p(s1 1)(s1 3)(s1 5)i j).
Proof.
 pose(earlier:=paid_right _ grant _ _ _ _ _ _ _ _ _ _ _ _ _ source bi bj first_children issued).
 pose(first0:=and_left _ _ _ boundary);pose(second0:=and_right _ _ _ boundary).
 assert(incoming:derives G(key Q true p(sk 1)(sk 3)(sk 5)i j)).
 {eapply change_key;[exact(and_left _ _ _ first0)|apply symmetry;exact(and_left _ _ _ installed)|apply symmetry;exact(and_right _ _ _ installed)|exact earlier]. }
 exact(after_keep incoming).
Qed.
Local Lemma last_key (last_hit:derives G(pick(box p s1 r1 d1 C1)Zero(r1 3)))
 (input:derives G(key Q true p(s1 1)(s1 3)(s1 5)i j)):
 derives G(key Q true p(s1 1)(r1 9)a1 i j).
Proof.
 pose(firstrow:=ArithmeticUniformSweepSite.parent second_site).
 pose(fit:=ArithmeticDevelopedPrefixSweep.right_bounds G p(s1 1)(s1 2)(s1 3)(s1 10)(s1 4)(s1 5)
  (row_bounds _ _ _ _ _ _ _ _ firstrow)).
 pose(earned:=paid_right _ grant _ _ _ _ _ _ _ _ _ _ _ _ _ fit bi bj last_children input).
 pose(cp0:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ second cp1).
 pose(eq:=ArithmeticFusedOccurrenceCopyBetaEdge.selected _ _ _ _ _ _ _ _ _ (and_left _ _ _ cp0)(and_right _ _ _ cp0)last_hit).
 eapply change_key;[apply eq_reflexivity|apply symmetry;exact(and_left _ _ _ eq)|apply symmetry;exact(and_right _ _ _ eq)|exact earned].
Qed.
Local Abbreviation readings:=(right_readings p s1 r1 a1 i j).
(** The source, the swept operand, and the selected replacement all have
    their own paid read in the later checker's physical tables. *)
Local Lemma reads_at_return (last_hit:derives G(pick(box p s1 r1 d1 C1)Zero(r1 3)))
 (next0:derives G(key Q true p(s1 1)(s1 3)(s1 5)i j)):
 derives G(Imp(shape(sk 3))readings).
Proof.
 pose(tables:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled second_site))))).
 pose(e0:=ArithmeticLiftedPassInvariant.trace_out _ _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ paid)))).
 pose(e1:=and_right _ _ _ (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ last_children)).
 pose(cp0:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ second cp1).
 pose(eq:=ArithmeticFusedOccurrenceCopyBetaEdge.selected _ _ _ _ _ _ _ _ _ (and_left _ _ _ cp0)(and_right _ _ _ cp0)last_hit).
 pose(paid1:=ArithmeticFusedOccurrenceCopyDeep.at_argument _ _ _ _ _ _ _ _ last_children).
 pose(answers:=ArithmeticFusedOccurrenceCopyRequests.use _ _ _ _ _ _ _ _ _ _ _ paid1 bi bj next0).
 apply imp_intro;match goal with |-derives ?J _=>assert(head:derives J(shape(s1 3)))end.
 {eapply change_shape;[apply under;exact(and_left _ _ _ later_right)|].
  eapply ArithmeticDevelopedLambdaFlow.sweep;[apply under;exact tables|apply under;exact e0|apply here]. }
 pose(lam1:=ArithmeticDevelopedLambdaFlow.sweep _ _ _ _ _ _ _ (under _ _ _ tables)(under _ _ _ e1)head).
 pose(output:=imp_elim _ _ _ (under _ _ _ answers)lam1).
 apply and_intro;[eapply ArithmeticFusedOccurrenceCopyCanonicalQuery.read_lambda;[apply under;exact next0|exact head]|apply and_intro;[exact output|]].
 eapply ArithmeticFusedOccurrenceCopyInterfaceUse.point;[apply under;exact(and_left _ _ _ eq)|apply under;exact(and_right _ _ _ eq)|exact output].
Qed.
(** The literal right child uses its own original reading. Its copy is read
    in the retained site's right row before either later sweep is used. *)
Theorem at_body_right S N g fl b
 (ranked:derives G(ArithmeticRankedRedexCases.model_at S))
 (issued:derives G(rd S N child b i j))
 (marked:derives G(Eq(r 11)(tag g fl b)))
 (align:derives G(ArithmeticUniformSweepBetaSource.align s r))
 (keep_site:ArithmeticUniformSweepSite.site G policy p q dk(appnode ok)sk(app F X))
 (select_last:derives G(pick(box p s1 r1 d1 C1)Zero(r1 3))):
 derives G(And(rd(par p)(sk 1)(sk 3)(sk 5)i j)
   readings).
Proof.
 pose(mdl:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ first).
 pose(raw:=ArithmeticFusedOccurrenceCopyBetaEdge.inner G p d old s r P C a h first cp).
 pose(pos:=and_left _ _ _ boundary).
 pose(image:=and_left _ _ _ (and_right _ _ _ pos));pose(label:=and_right _ _ _ (and_right _ _ _ pos)).
 assert(cp0:derives G(move(box p s r d C)Zero(r 6)(r 7)(app f child)(tag g fl b)(appl sk)(leftmark sk))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ raw))]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ raw))]];eqs. }
 pose(sons:=ArithmeticOccurrenceCopyDescent.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ raw)cp0).
 pose(view:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ first).
 assert(guard:derives G(ArithmeticSelectedStampProgram.selected(p 9)(ArithmeticUniformStampObservers.guard_size p)
       (Succ(s 1))Zero(app f child)(tag g fl b)(s 7))).
 {pose(rate:=and_left _ _ _ align);eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact view];eqs. }
 pose(gd:=and_right _ _ _ (ArithmeticSelectedStampViews.application G(ArithmeticUniformStampObservers.guard_size p)(p 9)(ArithmeticOffsetShiftEnvelopes.limit(p 1))(p 6)(Succ(s 1))Zero f child fl b g(s 7)ltac:(EAProofTactics.ProjectField.field mdl)guard)).
 assert(arg:ArithmeticDevelopedEnclosingRetainedLift.argument G(par p)(p 1)(p 3)d(s 1)(r 6)(r 7)(s 7)(r 8)).
 {constructor;[EAProofTactics.ProjectField.field mdl|exact(and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ first)))|EAProofTactics.ProjectField.field mdl|exact(ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ first)]. }
 pose(entries:=ArithmeticUniformSweepChildren.rows G p false ok sk mdl(ArithmeticUniformSweepSite.parent keep_site)(ArithmeticUniformSweepSite.checked keep_site)).
 pose(input:=ArithmeticDevelopedEnclosingRetainedLift.at_copy G(par p)(p 1)(p 3)d(s 1)(r 6)(r 7)(s 7)(r 8)(box p s r d C)p Zero(Succ(s 1))S N child b i j
   p(sk 0)(sk 1)(sk 3)(sk 5)(sk 7)(sk 8)arg(and_left _ _ _ raw)mdl ranked mdl issued(and_right _ _ _ (and_right _ _ _ sons))gd(and_right _ _ _ entries)).
 pose(key0:=after_keep(ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda _ _ _ _ _ _ _ _ input)).
 apply and_intro;[exact input|].
 exact(imp_elim _ _ _ (reads_at_return select_last key0)(ArithmeticDevelopedSelectedBody.shape_of_read _ _ _ _ _ _ _ input)).
Qed.
Section Registered.
Context (Y:ArithmeticSelectedStampWitness.settings)(Z:term)(family:ArithmeticOffsetSubstitutionSetup.parameters)(w z:fs)
 (x mark u mark0 W g gh D V ca cb book:term)
 (address:derives G(Eq(p 29)book))(width:derives G(Eq(p 30)(cap Y w)))(booked:derives G(table Y Z family w book))
 (original:derives G(reg Y Z family w z x mark u mark0 W g gh))(rt:track G p(z 4)u mark0(s 1)(s 3)(s 5))
 (product:derives G(Eq W(pi D V)))
 (grades:derives G(form(obs Y)(z 0)(z 1)D V ca i cb j))(neutral:derives G(Not(shape(s 3)))).
Local Definition from_row:=at_original_row G Y Z family w p z x mark u mark0 W g gh(s 1)(s 3)(s 5)D V ca i cb j book
 address width booked original rt product grades neutral.
Theorem at_registered (last_hit:derives G(pick(box p s1 r1 d1 C1)Zero(r1 3))):
 derives G(And(key Q true p(s1 1)(s1 3)(s1 5)i j)
 (And(key Q true p(s1 1)(r1 9)a1 i j)(Imp(shape(r 6))readings))).
Proof.
 pose(input:=at_next_child (snd(fst rt))from_row).
 pose(done0:=last_key last_hit input).
 apply and_intro;[exact input|apply and_intro;[exact done0|apply imp_intro]].
 eapply imp_elim;[apply under;exact(reads_at_return last_hit input)|].
 eapply change_shape;[apply symmetry,under;exact(and_left _ _ _ installed)|apply here].
Qed.
End Registered.
End Reachable.
(** The suffix witness stores the lifted parent edge and both child
    endpoints. Recover the raw substitution and the concrete stamp copy
    even though the existential row did not store these two fields. *)
Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Definition paired(p:fs)(j:nat):=match j with 0=>p 0|1=>p 1|2=>p 2|3=>p 3|4=>p 4|5=>p 5|S(S(S(S(S(S k)))))=>p k end.
Definition copy_box(p:fs)(i:nat):=match i with 0=>p 3|1=>p 2|2=>p 5|_=>p 4 end.
Local Lemma compare_son G q n t l N T L u a v b
 (model:derives G(valid q))(en:derives G(Eq n N))(et:derives G(Eq t T))(el:derives G(Eq l L))
 (one:derives G(seen q n t l u a))(two:derives G(seen q N T L v b)):
 derives G(And(Eq u v)(Eq a b)).
Proof.
 eapply(ArithmeticLiftedPassFunctionality.agree G(paired q) N T L u a v b);[exact(and_intro _ _ _ model model)| |exact two].
 eapply ArithmeticFactTransport.transport;[|exact one];eqs.
Qed.
Local Lemma reconstruct G q (v:fs)(ready:derives G(valid q))
 (left:derives G(ArithmeticLiftedPassConstructors.first q beta v))
 (right:derives G(ArithmeticLiftedPassConstructors.second q beta v))
 (parent:derives G(ArithmeticLiftedPassConstructors.parent q beta v)):
 derives G(move(copy_box q)Zero(v 8)(v 10)(v 11)(v 17)(v 12)(v 13)).
Proof.
 eapply(ArithmeticLiftedPassCases.invert G q(v 0)(app(v 1)(v 2))(tag(v 5)(v 3)(v 4))(v 12)(v 13));
 [exact(and_left _ _ _ ready)|exact parent|].
 intros J h more k w en et el eu ea children.
 rewrite ArithmeticBinaryConstructors.binary_rename in et;rewrite ArithmeticDevelopedPrefixedSpineFrame.tag_ren in el.
 destruct k as [[]|[]|hd|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 all: pose(lterm:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et);
 pose(stamps:=ArithmeticPairDeductions.second _ _ _ _ _ el);pose(lmark:=ArithmeticPairDeductions.first _ _ _ _ _ stamps);
 pose proof(more _ ready)as mdl;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in mdl;
 pose proof(more _ left)as lhs;unfold ArithmeticLiftedPassConstructors.first in lhs;
 rewrite ArithmeticLiftedPassFunctionality.seen_ren in lhs;
 change (derives J(seen(rr h q)(rn h(v 0))(rn h(v 1))(rn h(v 3))(rn h(lam(v 7)(v 11)))(rn h(bind(v 14)(v 15)(v 16)(v 17)))))in lhs;
 rewrite ArithmeticBinaryConstructors.binary_rename in lhs;
 unfold bind in lhs;rewrite !ArithmeticCallSyntax.pair_rename in lhs;
 pose(left0:=compare_son J(rr h q)_ _ _ _ _ _ _ _ _ _ mdl en lterm lmark(and_left _ _ _ children)lhs).
 - destruct hd;apply false_elim;(eapply ArithmeticTreeDeductions.unary_distinct;[|exact(and_left _ _ _ left0)];discriminate).
 - pose(rterm:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et);pose(rmark:=ArithmeticPairDeductions.second _ _ _ _ _ stamps).
   pose proof(more _ right)as rhs;unfold ArithmeticLiftedPassConstructors.second in rhs;rewrite ArithmeticLiftedPassFunctionality.seen_ren in rhs.
   pose(right0:=compare_son J(rr h q)_ _ _ _ _ _ _ _ _ _ mdl en rterm rmark(and_left _ _ _ (and_right _ _ _ children))rhs).
   pose(body0:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ (and_left _ _ _ left0)).
   pose(bodymark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ (and_right _ _ _ left0))).
   pose(u:=and_left _ _ _ right0);pose(a:=and_right _ _ _ right0).
   rewrite ArithmeticOccurrenceCopyDescent.move_ren;pose(actions:=and_right _ _ _ (and_right _ _ _ children)).
   apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ actions)]|eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ actions)]];eqs.
Qed.
Theorem at_crossing G p source child finish v (ready:derives G(valid(grid p)))
 (record:derives G(ArithmeticDevelopedKeepRight.crossing p source child finish v)):
 derives G(move(copy_box(grid p))Zero(v 8)(v 10)(v 11)(v 17)(v 12)(v 13)).
Proof.
 pose(c:=and_right _ _ _ (and_right _ _ _ record)).
 eapply(reconstruct G(grid p)v ready);[exact(and_left _ _ _ c)|exact(and_left _ _ _ (and_right _ _ _ c))|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ c)))].
Qed.
Local Lemma app_image G q k u t f x out (model:derives G(cm q))(body:derives G(Eq t(app f x)))
 (op:derives G(ArithmeticOccurrenceCopyDescent.subterm q k u t out)):derives G(ArithmeticFusedOccurrenceCopyHead.shape false out).
Proof.
 assert(raw:derives G(ArithmeticOccurrenceCopyDescent.subterm q k u(app f x)out))by(eapply ArithmeticFactTransport.transport;[|exact op];eqs).
 pose(view:=ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.AppNode(q 0)(q 1)k u f x out(and_left _ _ _ model)raw).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3);[|exact view];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 eapply ArithmeticFusedOccurrenceCopyHead.shape_at;eapply and_left;apply here.
Qed.
Local Lemma single_right G p n t l u a (fit:bds G p n t l)(node:derives G(now p n u a))(step:derives G(edge p n t l u a)):
 derives G(ArithmeticDevelopedQueryPath.path p(vertex n t l)(vertex n u a)).
Proof.
 destruct fit as [[bn bt]bl]. destruct(ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ node)as [[_ bu]ba].
 pose(w:=fun k=>nth k[n;t;l;Zero;u;a;Zero]Zero).
 eapply(ArithmeticDevelopedQueryPath.one G p w false);[intros k hk;unfold w;do 7(destruct k as [|k];[first[assumption|apply zero]|]);lia|exact(and_intro _ _ _ step node)].
Qed.
(** Re-establish the original right-child history at the contractum. *)
Local Lemma restart_split G p ch n out mark raw stamp arg am t l F X g L B i f k
 (table:derives G(bank p))(machine:derives G(cm k))(op:derives G(move k Zero arg am t l out mark))
 (body:derives G(Eq t(app f i)))(chosen:derives G(pick k Zero i))
 (et:derives G(Eq out(app F X)))(el:derives G(Eq mark(tag g L B)))
 (fit:bds G p n raw stamp)(post:derives G(now p n out mark))
 (prefix:derives G(ArithmeticDevelopedQueryPath.path p ch(vertex n raw stamp)))
 (child:derives G(edge p n raw stamp arg am)):
 derives G(ArithmeticDevelopedKeepRight.children p(vertex n out mark)ch n out mark).
Proof.
 assert(cp:derives G(move k Zero arg am t l(app F X)(tag g L B)))by
 (apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ op)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ op)]];eqs).
 pose(ident:=selected_address G k Zero arg am t l F X g L B f i machine body cp chosen).
 pose(x:=and_left _ _ _ ident);pose(b:=and_right _ _ _ ident).
 pose(at_app:=ArithmeticDevelopedOffsetFrame.named _ _ _ _ _ _ _ et el post).
 pose(observed:=and_right _ _ _ (ArithmeticDevelopedOffsetApplication.observed G p n F X g L B table at_app)).
 assert(e:derives G(edge p n raw stamp X B))by(eapply ArithmeticFactTransport.transport;[|exact child];eqs).
 destruct(ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ post)as [[bn bt]bm].
 eapply(ArithmeticDevelopedKeepRight.pack G p(vertex n out mark)ch n out mark F X g L B);
 [exact et|exact el|exact bt|exact bm|apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedQueryPath.bounded_code;assumption|
 exact(ArithmeticFusedPathClosure.compose _ _ _ _ _ _ prefix(single_right G p n raw stamp X B fit observed e))].
Qed.
Local Lemma restart_raw G p ch n out mark raw stamp arg am t l F X i f k
 (table:derives G(bank p))(machine:derives G(cm k))(op:derives G(move k Zero arg am t l out mark))
 (body:derives G(Eq t(app f i)))(chosen:derives G(pick k Zero i))
 (et:derives G(Eq out(app F X)))(fit:bds G p n raw stamp)(post:derives G(now p n out mark))
 (prefix:derives G(ArithmeticDevelopedQueryPath.path p ch(vertex n raw stamp)))
 (child:derives G(edge p n raw stamp arg am)):
 derives G(ArithmeticDevelopedKeepRight.children p(vertex n out mark)ch n out mark).
Proof.
 assert(cp:derives G(ArithmeticStampCopyProgram.copied(k 3)(k 2)am Zero(app f i)l mark))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ op)];eqs).
 eapply(ArithmeticStampCopyCases.invert G(ArithmeticStampCopyViews.parameters(k 2)(k 3)(k 1)(k 0)));[exact(and_right _ _ _ machine)|exact cp|].
 intros J h more kind s ea ek origin el er _ data;rewrite ArithmeticBinaryConstructors.binary_rename in origin.
 destruct kind as [|[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact origin];discriminate].
 rewrite ArithmeticDevelopedKeepRight.children_ren,ArithmeticFusedOccurrenceCopyTree.key_ren.
 eapply(restart_split J(rr h p)(rn h ch)(rn h n)(rn h out)(rn h mark)(rn h raw)(rn h stamp)(rn h arg)(rn h am)
  (rn h t)(rn h l)(rn h F)(rn h X)(s 7)(s 9)(s 10)(rn h i)(rn h f)(rr h k)).
 - moved more table ArithmeticUniformStampObservers.models_ren.
 - moved more machine ArithmeticOccurrenceCopyDescent.models_ren.
 - moved more op ArithmeticOccurrenceCopyDescent.move_ren.
 - pose proof(more _ body)as r0;cbn[rename_formula]in r0;rewrite ArithmeticBinaryConstructors.binary_rename in r0;exact r0.
 - moved more chosen ArithmeticFusedOccurrenceCopyChoice.picked_ren.
 - pose proof(more _ et)as r0;cbn[rename_formula]in r0;rewrite ArithmeticBinaryConstructors.binary_rename in r0;exact r0.
 - apply symmetry;exact er.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more fit).
 - moved more post ArithmeticDevelopedObservedNode.now_ren.
 - pose proof(more _ prefix)as pre;rewrite ArithmeticDevelopedQueryPath.path_ren,ArithmeticFusedOccurrenceCopyTree.key_ren in pre;exact pre.
 - moved more child ArithmeticLiftedPassInvariant.graph_ren.
Qed.
Theorem resume_after_beta G p source ch finish v f x
 (table:derives G(bank p))(ready:derives G(valid(grid p)))
 (record:derives G(ArithmeticDevelopedKeepRight.crossing p source ch finish v))
 (input:bds G p(v 0)(v 2)(v 4))(post:derives G(now p(v 0)(v 12)(v 13)))
 (body:derives G(Eq(v 11)(app f x)))(chosen:derives G(pick(copy_box(grid p))Zero x)):
 derives G(ArithmeticDevelopedKeepRight.children p(vertex(v 0)(v 12)(v 13))ch(v 0)(v 12)(v 13)).
Proof.
 pose(k:=copy_box(grid p));pose(cp:=at_crossing _ _ _ _ _ _ ready record).
 assert(model:derives G(cm k))by exact(and_right _ _ _ ready).
 pose(shape0:=app_image _ k Zero(v 8)(v 11)f x(v 12)model body(and_left _ _ _ cp)).
 eapply(ArithmeticDevelopedRegisteredLeaf.split_head G false (v 12)_ shape0);intros J h F X more result.
 rewrite ArithmeticDevelopedKeepRight.children_ren,ArithmeticFusedOccurrenceCopyTree.key_ren.
 eapply(restart_raw J(rr h p)(rn h ch)(rn h(v 0))(rn h(v 12))(rn h(v 13))(rn h(v 2))(rn h(v 4))(rn h(v 8))(rn h(v 10))
     (rn h(v 11))(rn h(v 17))F X(rn h x)(rn h f)(rr h k)).
 - moved more table ArithmeticUniformStampObservers.models_ren.
 - moved more model ArithmeticOccurrenceCopyDescent.models_ren.
 - moved more cp ArithmeticOccurrenceCopyDescent.move_ren.
 - pose proof(more _ body)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - moved more chosen ArithmeticFusedOccurrenceCopyChoice.picked_ren.
 - exact result.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more input).
 - moved more post ArithmeticDevelopedObservedNode.now_ren.
 - pose proof(more _ (and_left _ _ _ (and_right _ _ _ record)))as pre;rewrite ArithmeticDevelopedQueryPath.path_ren,ArithmeticFusedOccurrenceCopyTree.key_ren in pre;exact pre.
 - moved more (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ record)))) ArithmeticLiftedPassInvariant.graph_ren.
Qed.
Local Abbreviation hist:=ArithmeticDevelopedQueryPath.path.
Local Abbreviation crossed:=ArithmeticDevelopedKeepRight.crossed.
Local Abbreviation children:=ArithmeticDevelopedKeepRight.children.
Local Lemma same_vertex G p x y (bound:derives G(Le x(ArithmeticFusedOccurrenceCopyTree.size p)))(eq:derives G(Eq x y)):
 derives G(hist p x y).
Proof.
 eapply ArithmeticFusedPathClosure.edge;[exact bound|eapply left_equality;[exact eq|exact bound]|].
 intros J f more U size laws noticed.
 pose(cast:=eq_subst J(rn f x)(rn f y)(ArithmeticFiniteComprehension.member(shift_term U)(Var 0))(more _ eq)).
 unfold inst in cast;rewrite !ArithmeticFiniteSetActions.member_subst,!ArithmeticEquality.instantiate_shift_term in cast.
 exact(cast noticed).
Qed.
Local Lemma append_origin G p source ch t l finish
 (parent:derives G(hist p source t))(child:derives G(hist p ch l))(another:derives G(crossed p t l finish)):
 derives G(crossed p source ch finish).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 18(grid p 0));[|exact another];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticDevelopedKeepRight.crossed_ren.
 pose(f:=fun i=>18+i).
 match goal with |-derives (?A::?H) _=>pose(more:=ArithmeticSourceModelWitnesses.under_block 18 G(grid p 0)A);pose(c:=here H A)end.
 eapply(ArithmeticDevelopedKeepRight.witness _ (rr f p)(rn f source)(rn f ch)(rn f finish)Var).
 - intros i b;match goal with |-derives ?J _=>change(derives J (Le(Var i)(ArithmeticLiftedPassStorage.size(rr f p)(rn f(p 11)))))end.
   rewrite <-ArithmeticLiftedPassStorage.size_ren;apply under,ArithmeticClauseAssignments.variable_bound;exact b.
 - apply and_intro;[eapply ArithmeticFusedPathClosure.compose;[moved more parent ArithmeticDevelopedQueryPath.path_ren|exact(and_left _ _ _ c)]|].
   apply and_intro;[eapply ArithmeticFusedPathClosure.compose;[moved more child ArithmeticDevelopedQueryPath.path_ren|exact(and_left _ _ _ (and_right _ _ _ c))]|exact(and_right _ _ _ (and_right _ _ _ c))].
Qed.
Local Lemma continue_named G p source ch n u a F0 X0 g0 L0 B0 m F X g L B
 (models:derives G(bank p))(ready:derives G(ArithmeticLiftedPassConstructors.tables(grid p)))
 (start:bds G p n u a)(stop:bds G p m(app F X)(tag g L B))
 (eq:derives G(Eq u(app F0 X0)))(mark:derives G(Eq a(tag g0 L0 B0)))
 (parent:derives G(hist p source(vertex n u a)))(child:derives G(hist p ch(vertex n X0 B0)))
 (rest:derives G(hist p(vertex n u a)(vertex m(app F X)(tag g L B)))):
 derives G(Or(hist p ch(vertex m X B))(crossed p source ch(vertex m(app F X)(tag g L B)))).
Proof.
 destruct start as [[bn bt]ba];pose(t:=left_equality _ _ _ _ eq bt);pose(l:=left_equality _ _ _ _ mark ba).
 assert(same:derives G(Eq(vertex n u a)(vertex n(app F0 X0)(tag g0 L0 B0))))by
 (apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;assumption]).
 pose(forward:=same_vertex G p _ _ (ArithmeticDevelopedQueryPath.bounded_code G p n u a bn bt ba)same).
 pose(back:=same_vertex G p _ _ (ArithmeticDevelopedQueryPath.bounded_code G p n(app F0 X0)(tag g0 L0 B0)bn t l)(symmetry _ _ _ same)).
 pose(flow:=ArithmeticDevelopedKeepRight.right_route G p n F0 X0 g0 L0 B0 m F X g L B models ready(pair(pair bn t)l)stop
      (ArithmeticFusedPathClosure.compose _ _ _ _ _ _ back rest)).
 eapply or_elim;[exact flow|apply or_left;eapply ArithmeticFusedPathClosure.compose;[apply under;exact child|apply here]|].
 apply or_right;eapply append_origin;[apply under;exact(ArithmeticFusedPathClosure.compose _ _ _ _ _ _ parent forward)|apply under;exact child|apply here].
Qed.
Theorem remaining_suffix G p source ch v m F X g L B f x
 (models:derives G(bank p))(ready:derives G(valid(grid p)))
 (record:derives G(ArithmeticDevelopedKeepRight.crossing p source ch(vertex m(app F X)(tag g L B))v))
 (input:bds G p(v 0)(v 2)(v 4))(post:derives G(now p(v 0)(v 12)(v 13)))(dst:bds G p m(app F X)(tag g L B))
 (body:derives G(Eq(v 11)(app f x)))(chosen:derives G(pick(copy_box(grid p))Zero x)):
 derives G(Or(hist p ch(vertex m X B))(crossed p(vertex(v 0)(v 12)(v 13))ch(vertex m(app F X)(tag g L B)))).
Proof.
 pose(restarted:=resume_after_beta _ _ _ _ _ _ _ _ models ready record input post body chosen).
 pose(start:=ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ post).
 pose(rest:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ record))))).
 eapply(ArithmeticDevelopedKeepRight.open_children _ _ _ _ _ _ _ _ restarted);intros J z w more original.
 cbn[rename_formula];rewrite ArithmeticDevelopedQueryPath.path_ren,ArithmeticDevelopedKeepRight.crossed_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren,
 ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticDevelopedPrefixedSpineFrame.tag_ren.
 eapply(continue_named J(rr z p)(vertex(rn z(v 0))(rn z(v 12))(rn z(v 13)))(rn z ch)
  (rn z(v 0))(rn z(v 12))(rn z(v 13))(w 0)(w 1)(w 2)(w 3)(w 4)(rn z m)(rn z F)(rn z X)(rn z g)(rn z L)(rn z B)).
 - moved more models ArithmeticUniformStampObservers.models_ren.
 - pose proof(more _ (and_left _ _ _ ready))as tab.
   unfold ArithmeticLiftedPassConstructors.tables in tab|-*;rewrite ArithmeticLiftedPassProgram.model_ren in tab.
   assert(fields:forall i,rr z(grid p)i=grid(rr z p)i).
   {destruct i as [|[|[|[|[|i]]]]];[apply ArithmeticLiftedPassStorage.size_ren|reflexivity|reflexivity|reflexivity|reflexivity|apply ArithmeticLiftedPassStorage.bound_ren]. }
   rewrite <-!fields;exact tab.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more start).
 - pose(d:=ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more dst);rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in d;exact d.
 - exact(and_left _ _ _ original).
 - exact(and_left _ _ _ (and_right _ _ _ original)).
 - pose(path:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ original)));rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in path;exact path.
 - exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ original))).
 - pose proof(more _ rest)as suffix0;change(derives J(rename_formula z(hist p(vertex(v 0)(v 12)(v 13))(vertex m(app F X)(tag g L B)))))in suffix0.
   rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticBinaryConstructors.binary_rename,?ArithmeticDevelopedPrefixedSpineFrame.tag_ren in suffix0;exact suffix0.
Qed.
Theorem price_after_crossing G Q p source n t l v m F X g L B fn child i j
 (models:derives G(bank p))(ready:derives G(valid(grid p)))
 (record:derives G(ArithmeticDevelopedKeepRight.crossing p source(vertex n t l)(vertex m(app F X)(tag g L B))v))
 (initial:bds G p n t l)(issued:derives G(rd(par p)n t l i j))
 (input:bds G p(v 0)(v 2)(v 4))(post:derives G(now p(v 0)(v 12)(v 13)))(dst:bds G p m(app F X)(tag g L B))
 (body:derives G(Eq(v 11)(app fn child)))(chosen:derives G(pick(copy_box(grid p))Zero child)):
 derives G(Or(span Q p m X B i j)(crossed p(vertex(v 0)(v 12)(v 13))(vertex n t l)(vertex m(app F X)(tag g L B)))).
Proof.
 pose(path:=remaining_suffix G p source(vertex n t l)v m F X g L B fn child models ready record input post dst body chosen).
 pose(seed:=ArithmeticDevelopedKeepRight.seed_price G Q p n t l i j initial issued).
 eapply or_elim;[exact path|apply or_left|apply or_right,here].
 apply ArithmeticFusedOccurrenceCopyQuerySpan.introduce;intros J f Z more small laws.
 pose proof(more _ (here G (hist p(vertex n t l)(vertex m X B))))as actual;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in actual.
 eapply ArithmeticFusedPathClosure.use_link;[exact(and_right _ _ _ (and_right _ _ _ actual))|exact small| |].
 - rewrite ArithmeticDevelopedQueryPath.condition_at;apply ArithmeticBoundedQuantifierBlocks.introduce.
   exact(and_right _ _ _ (ArithmeticBoundedQuantifierBlocks.fresh 7 _ J _ laws)).
 - assert(h0:derives (hist p(vertex n t l)(vertex m X B)::G)(span Q p n t l i j))by(apply under;exact seed).
   eapply ArithmeticFusedOccurrenceCopyQuerySpan.specialize;[exact small|moved more h0 ArithmeticFusedOccurrenceCopyQuerySpan.span_ren|exact laws].
Qed.
End ArithmeticDevelopedBetaCrossing.
Print Assumptions ArithmeticDevelopedBetaCrossing.selected_address.
Print Assumptions ArithmeticDevelopedBetaCrossing.two_offsets.
Print Assumptions ArithmeticDevelopedBetaCrossing.at_next_child.
Print Assumptions ArithmeticDevelopedBetaCrossing.at_registered.
Print Assumptions ArithmeticDevelopedBetaCrossing.at_body_right.
Print Assumptions ArithmeticDevelopedBetaCrossing.at_original_row.
Print Assumptions ArithmeticDevelopedBetaCrossing.at_crossing.
Print Assumptions ArithmeticDevelopedBetaCrossing.resume_after_beta.
Print Assumptions ArithmeticDevelopedBetaCrossing.remaining_suffix.
Print Assumptions ArithmeticDevelopedBetaCrossing.price_after_crossing.
