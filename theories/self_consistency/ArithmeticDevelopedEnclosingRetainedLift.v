(** Transport a retained lambda's two prices under a previous binder copy.
    The shifted operand has its own rank table and scope certificate. The
    lexical guard still comes from the actual physical sweep. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticBinaryConstructors
 ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampProgram
 ArithmeticSelectedStampViews ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftCoherenceSetup
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceBinderAction ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticFusedOccurrenceCopySweepChain ArithmeticOccurrenceRouteAlternatives ArithmeticOffsetGradeRecovery ArithmeticRankStampShiftSupply
 ArithmeticFusedSymbolicGuardedCopyGrade ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticUniformLambdaView ArithmeticDevelopedReturnedBinderOrigin ArithmeticFusedPathDeclarationNestedReturn ArithmeticCallSyntax ArithmeticPairDeductions
 ArithmeticFusedOccurrenceCopyTransport ArithmeticDomainSyntax ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta
 ArithmeticOccurrenceCopyCarrier ArithmeticStampCopySupply ArithmeticUniformContractumSupply ArithmeticFusedOccurrenceCopyRootedDeadline ArithmeticLiftedPassEdges.
Module ArithmeticDevelopedEnclosingRetainedLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation table:=ArithmeticOffsetGradeRecovery.table. Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation entry:=ArithmeticRankedRedexCases.entry. Local Abbreviation bank:=ArithmeticUniformStampObservers.models.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation action:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation raise0:=ArithmeticOccurrenceBinderAction.raised. Local Abbreviation scoped P R n x:=(fact R(Succ P)Scope[n;x]).
Local Abbreviation guarded p n k t l g:=(ArithmeticSelectedStampProgram.selected(p 9)(ArithmeticUniformStampObservers.guard_size p)n k t l g).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Local Ltac row_lift m h:=let a:=fresh in unfold entry in h;pose proof(m _ h)as a;rewrite ArithmeticRankedRedexProgram.fact_rename in a;exact a.
Record argument G w P R d n x l g h : Type := Argument {
 arg_rank : derives G(rank w);
 arg_row : derives G(entry w d n x l g h);
 arg_syntax : derives G(model P R(Succ P));
 arg_scope : derives G(scoped P R n x)
}.
Lemma later G w P R d n x l g h (arg:argument G w P R d n x l g h) J f (more:ext G J f):
 argument J(rr f w)(rn f P)(rn f R)(rn f d)(rn f n)(rn f x)(rn f l)(rn f g)(rn f h).
Proof.
 destruct arg as [mk at0 raw scope];constructor.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more mk).
 - row_lift more at0.
 - lift more raw model_rename.
 - lift more scope fact_rename.
Qed.
Lemma raised G w P R d n x l g h box up goal (arg:argument G w P R d n x l g h)(machine:derives G(cm box))
 (actual:derives G(raise0 box x up))
 (go:forall J f A B Z,ext G J f->
  argument J(table(ArithmeticRankStampShiftSupply.size(rn f(w 0))A)Z B(Succ A))A B(rn f d)(Succ(rn f n))(rn f up)(rn f l)(rn f g)(rn f h)->
  derives J(rename_formula f goal)):derives G goal.
Proof.
 destruct arg as [mk at0 raw scope].
 eapply(ArithmeticRankStampShiftSupply.fresh G(w 0)(w 1)(w 2)(w 3)P R(box 0)(box 1)d n x l g h Zero up goal
  mk at0 raw(and_left _ _ _ machine)(zero _ _)scope actual).
 intros J f A B Z more raw1 rank1 scope1 row1;apply(go J f A B Z more);constructor;assumption.
Qed.

Local Ltac lift_selected m h:=let a:=fresh in pose proof(m _ h)as a;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in a;exact a.
Local Ltac lift_action m h:=let a:=fresh in pose proof(m _ h)as a;rewrite ArithmeticOccurrenceCopyDescent.move_ren in a;exact a.
Local Ltac lift_stamp m h:=let a:=fresh in pose proof(m _ h)as a;cbn[rename_formula]in a;unfold bind in a;rewrite !ArithmeticCallSyntax.pair_rename in a;exact a.

Lemma project G w P R d n x l g h box p k depth A t root price lhs rhs out lab B u root1 price1 left right goal
 (arg:argument G w P R d n x l g h)(machine:derives G(cm box))(bk:derives G(bank p))
 (copy:derives G(action box k x l(lam A t)(bind root price lhs rhs)out lab))
 (selected:derives G(guarded p depth k(lam A t)(bind root price lhs rhs)g))
 (newterm:derives G(Eq out(lam B u)))(newmark:derives G(Eq lab(bind root1 price1 left right)))
 (go:forall J f a m v up,ext G J f->
    argument J a m v (rn f d)(Succ(rn f n))up(rn f l)(rn f g)(rn f h)->
    derives J(Eq(rn f root)(rn f root1))->derives J(Eq(rn f price)(rn f price1))->
    derives J(raise0(rr f box)(rn f x)up)->
    derives J(action(rr f box)(Succ(rn f k))up(rn f l)(rn f t)(rn f rhs)(rn f u)(rn f right))->
    derives J(guarded(rr f p)(Succ(rn f depth))(Succ(rn f k))(rn f t)(rn f rhs)(rn f g))->derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(child:=and_right _ _ _ (ArithmeticSelectedStampViews.binder G(ArithmeticUniformStampObservers.guard_size p)(p 9)(ArithmeticOffsetShiftEnvelopes.limit(p 1))(p 6)
 depth k A t lhs rhs root price g true ltac:(field bk)selected)).
 eapply(ArithmeticOccurrenceBinderAction.children G box k x l A t lhs rhs root price out lab goal machine copy).
 intros J f B0 u0 l0 r0 up more et el acts.
 pose proof(more _ newterm)as target;cbn[rename_formula]in target;rewrite ArithmeticBinaryConstructors.binary_rename in target.
 pose proof(more _ newmark)as mark;cbn[rename_formula]in mark;unfold bind in mark;rewrite !ArithmeticCallSyntax.pair_rename in mark.
 pose(eu:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ et)target)).
 pose(eq0:=transitivity _ _ _ _ (symmetry _ _ _ el)mark).
 pose(header:=ArithmeticPairDeductions.first _ _ _ _ _ eq0).
 pose(er:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ eq0)).
 pose(ac:=and_right _ _ _ (and_right _ _ _ acts)).
 assert(step:derives J(action(rr f box)(Succ(rn f k))up(rn f l)(rn f t)(rn f rhs)(rn f u)(rn f right))).
 { apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ ac)| |exact(and_right _ _ _ ac)];eqs. }
 pose(shift:=and_left _ _ _ acts).
 eapply(raised J(rr f w)(rn f P)(rn f R)(rn f d)(rn f n)(rn f x)(rn f l)(rn f g)(rn f h)(rr f box)up(rename_formula f goal)
  (later _ _ _ _ _ _ _ _ _ _ arg J f more)ltac:(lift more machine ArithmeticOccurrenceCopyDescent.models_ren)shift).
 intros L z B1 V Z next ranked;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fz:=fun i=>z(f i));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more next).
 eapply(go L fz _ B1 V(rn z up)both).
 - cbn[rename_term]in ranked;repeat rewrite rename_term_comp in ranked;exact ranked.
 - pose(h0:=next _ (ArithmeticPairDeductions.first _ _ _ _ _ header));cbn[rename_formula]in h0;rewrite !rename_term_comp in h0;exact h0.
 - pose(h0:=next _ (ArithmeticPairDeductions.second _ _ _ _ _ header));cbn[rename_formula]in h0;rewrite !rename_term_comp in h0;exact h0.
 - pose proof(next _ shift)as sh;rewrite ArithmeticOccurrenceBinderAction.raised_ren in sh;unfold raise0,rr in sh;cbn beta in sh;rewrite !rename_term_comp in sh;exact sh.
 - pose proof(next _ step)as lifted;rewrite ArithmeticOccurrenceCopyDescent.move_ren in lifted;unfold action,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,rr in lifted;cbn beta in lifted;cbn[rename_term]in lifted;repeat rewrite rename_term_comp in lifted;exact lifted.
 - lift_selected both child.
Qed.
Local Abbreviation side:=ArithmeticFusedOccurrenceCopySweepCode.side.

Theorem at_views G w P R d n x l g h box p k depth S N t b i j s T m u a I J v
 (arg:argument G w P R d n x l g h)(machine:derives G(cm box))(bk:derives G(bank p))
 (ms:derives G(rank S))(mt:derives G(rank T))
 (before:derives G(side(S 0)(S 1)N t b i j s 0))
 (copy:derives G(action box k x l t b u a))(selected:derives G(guarded p depth k t b g))
 (after:derives G(side(T 0)(T 1)m u a I J v 0)):derives G(And(Eq i I)(Eq j J)).
Proof.
 pose(et:=and_left _ _ _ before);pose(eb:=and_left _ _ _ (and_right _ _ _ before)).
 assert(cp:derives G(action box k x l(lam(s 0)(s 1))(bind(s 2)i(s 3)(s 4))u a)).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ copy)]|
    eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ copy)]];eqs. }
 assert(sel:derives G(guarded p depth k(lam(s 0)(s 1))(bind(s 2)i(s 3)(s 4))g)).
 {eapply ArithmeticFactTransport.transport;[|exact selected];eqs. }
 eapply(project G w P R d n x l g h box p k depth(s 0)(s 1)(s 2)i(s 3)(s 4)u a(v 0)(v 1)(v 2)I(v 3)(v 4)
    _ arg machine bk cp sel (and_left _ _ _ after)(and_left _ _ _ (and_right _ _ _ after))).
 intros K f S1 A B up more ranked root_eq price_eq sh right sel1.
 apply and_intro;[exact price_eq|].
 destruct ranked as [model1 arg1 raw1 scope1].
 pose(pp:=rr f p);pose proof(more _ bk)as bk1;rewrite ArithmeticUniformStampObservers.models_ren in bk1.
 eapply(ArithmeticFusedSymbolicGuardedCopyGrade.copy K(rr f S)(rn f(s 5))(Succ(rn f N))(rn f(s 1))(rn f(s 4))(rn f j)(rn f(s 6))
 S1(rn f d)(Succ(rn f n))up(rn f l)(rn f g)(rn f h)
 (rr f T)(rn f(v 5))(Succ(rn f m))(rn f(v 1))(rn f(v 4))(rn f J)(rn f(v 6))
 (rr f box)(Succ(rn f k))(ArithmeticUniformStampObservers.guard_size pp)(pp 9)(ArithmeticOffsetShiftEnvelopes.limit(pp 1))(pp 6)(Succ(rn f depth))).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ms).
 - pose proof(more _ before)as old;rewrite ArithmeticFusedOccurrenceCopySweepChain.side_ren in old;exact(and_right _ _ _ (and_right _ _ _ old)).
 - exact model1.
 - exact arg1.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more mt).
 - pose proof(more _ after)as dst;rewrite ArithmeticFusedOccurrenceCopySweepChain.side_ren in dst;exact(and_right _ _ _ (and_right _ _ _ dst)).
 - lift more machine ArithmeticOccurrenceCopyDescent.models_ren.
 - exact right.
 - exact(ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ bk1))))).
 - field bk1.
 - exact sel1.
Qed.
Theorem at_readings G w P R d n x l g h box p k depth S N t b i j T m u a I J
 (arg:argument G w P R d n x l g h)(machine:derives G(cm box))(bk:derives G(bank p))
 (ms:derives G(rank S))(mt:derives G(rank T))(before:derives G(reading S N t b i j))
 (copy:derives G(action box k x l t b u a))(selected:derives G(guarded p depth k t b g))
 (after:derives G(reading T m u a I J)):derives G(reading T m u a i j).
Proof.
 assert(prices:derives G(And(Eq i I)(Eq j J))).
 { eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true S t b N i j);[exact before|];
 intros K f s more limits first_view.
 pose(arg1:=later _ _ _ _ _ _ _ _ _ _ arg K f more);
 pose(ms1:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ms);
 pose(mt1:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more mt);
 pose proof(more _ after)as last;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in last;
 pose proof(more _ copy)as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cp;
 pose proof(more _ selected)as sel;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in sel;
 pose proof(more _ machine)as mach;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mach;
 pose proof(more _ bk)as bk1;rewrite ArithmeticUniformStampObservers.models_ren in bk1.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language K true(rr f T)(rn f u)(rn f a)(rn f m)(rn f I)(rn f J));[exact last|];
 intros L z v next bounds second_view;
 change (derives K(side(rn f(S 0))(rn f(S 1))(rn f N)(rn f t)(rn f b)(rn f i)(rn f j)s 0))in first_view;
 pose proof(next _ first_view)as old;rewrite ArithmeticFusedOccurrenceCopySweepChain.side_ren in old;
 eapply(at_views L(rr z(rr f w))(rn z(rn f P))(rn z(rn f R)) _ _ _ _ _ _(rr z(rr f box))(rr z(rr f p)) _ _
   (rr z(rr f S)) _ _ _ _ _ (rr z s)(rr z(rr f T)) _ _ _ _ _ v).
 all: first[exact(later _ _ _ _ _ _ _ _ _ _ arg1 L z next)|lift next mach ArithmeticOccurrenceCopyDescent.models_ren|
 lift next bk1 ArithmeticUniformStampObservers.models_ren|exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ next ms1)|
 exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ next mt1)|exact old|lift_action next cp|lift_selected next sel|exact second_view].
 }
 exact(ArithmeticDevelopedReturnedBinderOrigin.regrade G T m u a I J i j after (symmetry _ _ _ (and_left _ _ _ prices))(symmetry _ _ _ (and_right _ _ _ prices))).
Qed.
Lemma at_shape G w P R d n x l g h box p k depth S N t b i j q e m u a out flag B z
 (arg:argument G w P R d n x l g h)(machine:derives G(cm box))(bk:derives G(bank p))
 (ms:derives G(rank S))(bq:derives G(bank q))(before:derives G(reading S N t b i j))
 (copy:derives G(action box k x l t b u a))(selected:derives G(guarded p depth k t b g))
 (target:derives G(row q e m u a out flag))(shape:derives G(Eq u(lam B z))):derives G(reading(pars q)m u a i j).
Proof.
 eapply(ArithmeticFusedOccurrenceCopyTransport.destination G q e m u a out flag B z _ bq target shape).
 intros K f I J more last;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 eapply(at_readings K(rr f w)(rn f P)(rn f R)(rn f d)(rn f n)(rn f x)(rn f l)(rn f g)(rn f h)(rr f box)(rr f p)(rn f k)(rn f depth)
  (rr f S)(rn f N)(rn f t)(rn f b)(rn f i)(rn f j)(pars(rr f q))(rn f m)(rn f u)(rn f a)I J).
 - exact(later _ _ _ _ _ _ _ _ _ _ arg K f more).
 - lift more machine ArithmeticOccurrenceCopyDescent.models_ren.
 - lift more bk ArithmeticUniformStampObservers.models_ren.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ms).
 - pose proof(more _ bq)as qq;rewrite ArithmeticUniformStampObservers.models_ren in qq;field qq.
 - lift more before ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 - lift_action more copy.
 - lift_selected more selected.
 - exact last.
Qed.

Lemma image G S N t b i j box k x l u a goal (source:derives G(reading S N t b i j))
 (mach:derives G(cm box))(copy:derives G(action box k x l t b u a))
 (go:forall K f A z,ext G K f->derives K(Eq(rn f u)(lam A z))->derives K(rename_formula f goal)):derives G goal.
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true S t b N i j);[exact source|].
 intros K f s more limits first_view.
 pose(et:=and_left _ _ _ first_view);pose(eb:=and_left _ _ _ (and_right _ _ _ first_view)).
 pose proof(more _ copy)as action1;rewrite ArithmeticOccurrenceCopyDescent.move_ren in action1.
 assert(cp:derives K(action(rr f box)(rn f k)(rn f x)(rn f l)(lam(s 0)(s 1))(bind(s 2)(rn f i)(s 3)(s 4))(rn f u)(rn f a))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ action1)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ action1)]];eqs. }
 eapply(ArithmeticOccurrenceBinderAction.children K(rr f box)(rn f k)(rn f x)(rn f l)(s 0)(s 1)(s 3)(s 4)(s 2)(rn f i)(rn f u)(rn f a)
  (rename_formula f goal) ltac:(lift more mach ArithmeticOccurrenceCopyDescent.models_ren) cp).
 intros L z A B L1 R1 up next raw stamp steps;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(go L(fun k=>z(f k))A B(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next));rewrite rename_term_comp in raw;exact raw.
Qed.
Theorem at_copy G w P R d n x l g h box p k depth S N t b i j q e m u a out flag
 (arg:argument G w P R d n x l g h)(machine:derives G(cm box))(bk:derives G(bank p))
 (ms:derives G(rank S))(bq:derives G(bank q))(before:derives G(reading S N t b i j))
 (copy:derives G(action box k x l t b u a))(selected:derives G(guarded p depth k t b g))
 (target:derives G(row q e m u a out flag)):derives G(reading(pars q)m u a i j).
Proof.
 eapply(image G S N t b i j box k x l u a _ before machine copy).
 intros K f B z more shape;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 eapply(at_shape K(rr f w)(rn f P)(rn f R)(rn f d)(rn f n)(rn f x)(rn f l)(rn f g)(rn f h)(rr f box)(rr f p)(rn f k)(rn f depth)
  (rr f S)(rn f N)(rn f t)(rn f b)(rn f i)(rn f j)(rr f q)(rn f e)(rn f m)(rn f u)(rn f a)(rn f out)(rn f flag)B z).
 - exact(later _ _ _ _ _ _ _ _ _ _ arg K f more).
 - lift more machine ArithmeticOccurrenceCopyDescent.models_ren.
 - lift more bk ArithmeticUniformStampObservers.models_ren.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ms).
 - lift more bq ArithmeticUniformStampObservers.models_ren.
 - lift more before ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 - lift_action more copy.
 - lift_selected more selected.
 - lift more target ArithmeticUniformStampObservers.row_ren.
 - exact shape.
Qed.
Lemma at_child G w P R d n x l g h box p k depth A t head fee lhs rhs out mark B u root price left right S N i j q e m grade flag
 (arg:argument G w P R d n x l g h)(machine:derives G(cm box))(bk:derives G(bank p))
 (copy:derives G(action box k x l(lam A t)(bind head fee lhs rhs)out mark))
 (sel:derives G(guarded p depth k(lam A t)(bind head fee lhs rhs)g))
 (dst:derives G(Eq out(lam B u)))(lab:derives G(Eq mark(bind root price left right)))
 (ms:derives G(rank S))(before:derives G(reading S N t rhs i j))
 (bq:derives G(bank q))(post:derives G(row q e m u right grade flag)):derives G(reading(pars q)m u right i j).
Proof.
 eapply(project G w P R d n x l g h box p k depth A t head fee lhs rhs out mark B u root price left right _ arg machine bk copy sel dst lab).
 intros K f a ar rr0 up more ranked rh rp sh step selected;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 eapply(at_copy K a ar rr0(rn f d)(Succ(rn f n))up(rn f l)(rn f g)(rn f h)(rr f box)(rr f p)(Succ(rn f k))(Succ(rn f depth))
 (rr f S)(rn f N)(rn f t)(rn f rhs)(rn f i)(rn f j)(rr f q)(rn f e)(rn f m)(rn f u)(rn f right)(rn f grade)(rn f flag)).
 - exact ranked.
 - lift more machine ArithmeticOccurrenceCopyDescent.models_ren.
 - lift more bk ArithmeticUniformStampObservers.models_ren.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ms).
 - lift more bq ArithmeticUniformStampObservers.models_ren.
 - lift more before ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 - exact step.
 - exact selected.
 - lift more post ArithmeticUniformStampObservers.row_ren.
Qed.
Lemma child_row G q e m out lab g hf B u root price left right goal
 (bk:derives G(bank q))(rt:derives G(row q e m out lab g hf))(shape:derives G(Eq out(lam B u)))
 (stamp:derives G(Eq lab(bind root price left right)))
 (go:forall J f j h,ext G J f->derives J(row(rr f q)(rn f e)(Succ(rn f m))(rn f u)(rn f right)j h)->derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(rt0:=ArithmeticUniformLambdaView.move _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity G _)(eq_reflexivity G _)shape rt).
 eapply(ArithmeticUniformLambdaView.observe G q e m B u lab g hf goal bk rt0).
 intros J f l0 r0 i j c h flag more view.
 pose proof(more _ stamp)as wanted;cbn[rename_formula]in wanted;unfold bind in wanted;rewrite !ArithmeticCallSyntax.pair_rename in wanted.
 pose(he:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ view))wanted).
 pose(re:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ he)).
 pose(actual:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ view))).
 apply(go J f j flag more);apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ actual)]|apply and_intro;
  [eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ actual))]|
   eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ actual))]]];eqs.
Qed.

Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation aligned:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation copy_certificate:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post.

Local Abbreviation carrier p s r d cp:=(ArithmeticOccurrenceCopyCarrier.fields(r 0)(r 1)(ArithmeticStampCopySupply.copy_cap(worker p s r d))cp).
Lemma frame_action G p s r d old F cp mark flag A t head fee lhs rhs
 (fr:frame G p old s d r F)(cert:derives G(copy_certificate(worker p s r d)cp mark flag))
 (src_term:derives G(Eq(r 3)(lam A t)))(src_mark:derives G(Eq(r 11)(bind head fee lhs rhs))):
 derives G(And(cm(carrier p s r d cp))(action(carrier p s r d cp)Zero(r 6)(r 7)(lam A t)(bind head fee lhs rhs)(r 9)mark)).
Proof.
 apply and_intro.
 - apply and_intro;[exact(ArithmeticUniformSweepBetaSource.operation_model _ _ _ _ _ _ _ fr)|exact(and_left _ _ _ cert)].
 - apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ fr)]|
     eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ cert))]];eqs.
Qed.

Theorem at_firing G p s r d old F cp mark flag A t head fee lhs rhs B u root price left right S N i j
 (fr:frame G p old s d r F)(al:derives G(aligned s r))(cert:derives G(copy_certificate(worker p s r d)cp mark flag))
 (last:derives G(post p s r d mark flag))
 (src_term:derives G(Eq(r 3)(lam A t)))(src_mark:derives G(Eq(r 11)(bind head fee lhs rhs)))
 (dst_term:derives G(Eq(r 9)(lam B u)))(dst_mark:derives G(Eq mark(bind root price left right)))
 (ms:derives G(rank S))(before:derives G(reading S N t rhs i j)):
 derives G(reading(pars p)(Succ(s 1))u right i j).
Proof.
 pose(bk:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(box:=carrier p s r d cp).
 pose(data:=frame_action _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr cert src_term src_mark).
 pose(machine:=and_left _ _ _ data);pose(actual:=and_right _ _ _ data).
 pose(view:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 pose(ag:=and_left _ _ _ al).
 assert(guard:derives G(guarded p(Succ(s 1))Zero(lam A t)(bind head fee lhs rhs)(s 7))).
 {eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact view];eqs. }
 assert(arg:argument G(pars p)(p 1)(p 3)d(s 1)(r 6)(r 7)(s 7)(r 8)).
 {constructor;[field bk|exact(and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ fr)))|
    field bk|exact(ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ fr)]. }
 eapply(child_row G p d(s 1)(r 9)mark(s 10)flag B u root price left right _ bk (and_left _ _ _ last)dst_term dst_mark).
 intros K f j1 h1 more child;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose proof(more _ actual)as cp1;rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticBinaryConstructors.binary_rename in cp1;unfold bind in cp1;rewrite !ArithmeticCallSyntax.pair_rename in cp1.
 pose proof(more _ guard)as gd;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren,ArithmeticBinaryConstructors.binary_rename in gd;unfold bind in gd;rewrite !ArithmeticCallSyntax.pair_rename in gd.
 pose proof(more _ bk)as bk1;rewrite ArithmeticUniformStampObservers.models_ren in bk1.
 eapply(at_child K(rr f(pars p))(rn f(p 1))(rn f(p 3))(rn f d)(rn f(s 1))(rn f(r 6))(rn f(r 7))(rn f(s 7))(rn f(r 8))(rr f box)(rr f p)Zero(Succ(rn f(s 1)))
  (rn f A)(rn f t)(rn f head)(rn f fee)(rn f lhs)(rn f rhs)(rn f(r 9))(rn f mark)
  (rn f B)(rn f u)(rn f root)(rn f price)(rn f left)(rn f right)(rr f S)(rn f N)(rn f i)(rn f j)
  (rr f p)(rn f d)(Succ(rn f(s 1)))j1 h1).
 - exact(later _ _ _ _ _ _ _ _ _ _ arg K f more).
 - lift more machine ArithmeticOccurrenceCopyDescent.models_ren.
 - exact bk1.
 - exact cp1.
 - exact gd.
 - pose proof(more _ dst_term)as et;cbn[rename_formula]in et;rewrite ArithmeticBinaryConstructors.binary_rename in et;exact et.
 - lift_stamp more dst_mark.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ms).
 - lift more before ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 - exact bk1.
 - exact child.
Qed.
Theorem from_frame G p s r d old F cp mark flag A t head fee lhs rhs S N i j goal
 (fr:frame G p old s d r F)(al:derives G(aligned s r))(cert:derives G(copy_certificate(worker p s r d)cp mark flag))
 (last:derives G(post p s r d mark flag))
 (src_term:derives G(Eq(r 3)(lam A t)))(src_mark:derives G(Eq(r 11)(bind head fee lhs rhs)))
 (ms:derives G(rank S))(before:derives G(reading S N t rhs i j))
 (go:forall K f B u left right,ext G K f->
   derives K(Eq(rn f(r 9))(lam B u))->derives K(Eq(rn f mark)(bind(rn f head)(rn f fee)left right))->
   derives K(reading(pars(rr f p))(Succ(rn f(s 1)))u right(rn f i)(rn f j))->derives K(rename_formula f goal)):
 derives G goal.
Proof.
 pose(data:=frame_action _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr cert src_term src_mark).
 eapply(ArithmeticOccurrenceBinderAction.children G(carrier p s r d cp)Zero(r 6)(r 7)A t lhs rhs head fee(r 9)mark goal
  (and_left _ _ _ data)(and_right _ _ _ data)).
 intros K f B u left right up more et el steps.
 apply(go K f B u left right more et el).
 pose(fr1:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ more fr).
 pose proof(more _ cert)as cert1;rewrite ArithmeticFusedOccurrenceCopyRootedDeadline.certified_ren in cert1.
 rewrite(ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren p s r d f))in cert1.
 eapply(at_firing K(rr f p)(rr f s)(rr f r)(rn f d)old _ (rn f cp)(rn f mark)(rn f flag)(rn f A)(rn f t)
 (rn f head)(rn f fee)(rn f lhs)(rn f rhs)B u(rn f head)(rn f fee)left right(rr f S)(rn f N)(rn f i)(rn f j)fr1).
 - exact(more _ al).
 - exact cert1.
 - lift more last ArithmeticUniformSweepBeta.post_ren.
 - pose proof(more _ src_term)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - lift_stamp more src_mark.
 - exact et.
 - exact el.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ms).
 - lift more before ArithmeticFusedOccurrenceCopyInterface.reading_ren.
Qed.
End ArithmeticDevelopedEnclosingRetainedLift.
Print Assumptions ArithmeticDevelopedEnclosingRetainedLift.at_copy.
Print Assumptions ArithmeticDevelopedEnclosingRetainedLift.at_child.
Print Assumptions ArithmeticDevelopedEnclosingRetainedLift.at_firing.
Print Assumptions ArithmeticDevelopedEnclosingRetainedLift.from_frame.
