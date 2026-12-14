(** Bounded induction on the number of sweeps, simultaneously for all
    inputs and histories in the two fixed tables. A step may use every
    history at the preceding clock, including the operand's future tail. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticUniversalBlocks ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticUniformHistoryStamp ArithmeticUniformRankedNodes ArithmeticRankedCompactRows
 ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticNormalHistoryNodeSyntax ArithmeticNormalHistoryTraversal
 ArithmeticFusedZeroSelection ArithmeticSourceModelWitnesses ArithmeticGuardedSweepRemainder ArithmeticGuardedJointHistoryReturn
 ArithmeticParallelPassObservation ArithmeticLambdaWorkerProfile ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Module ArithmeticDevelopedHistoryClock.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation store:=ArithmeticNormalHistorySyntax.storage.
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls. Local Abbreviation fs:=(nat->term).
Definition room (p:fs) V:=sum[p 1;rank p;Exp(Succ V);store V].
Lemma room_ren p V f:rn f(room p V)=room(ren f p)(rn f V).
Proof. unfold room,sum;cbn[fold_right rename_term];rewrite ArithmeticUniformStampObservers.rank_ren,ArithmeticNormalHistorySyntax.storage_rename;reflexivity. Qed.
Lemma room_sub p V f:st f(room p V)=room(sub f p)(st f V).
Proof. unfold room,sum;cbn[fold_right subst_term];rewrite ArithmeticUniformSweepActions.rank_sub,ArithmeticNormalHistorySyntax.storage_subst;reflexivity. Qed.
Definition point A p V Q d n x z g H:=Imp(hist V Q n x z d H)(Imp(live A p d n x g)(live A p Zero n z g)).
Definition line A p V Q d:=alls 5(room p V)
 (point A(ren(fun j=>5+j)p)(up 5 V)(up 5 Q)(up 5 d)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property A p V Q:=line A(ren S p)(shift_term V)(shift_term Q)(Var 0).
Lemma point_ext A p q V Q d n x z g H (e:forall i,p i=q i):point A p V Q d n x z g H=point A q V Q d n x z g H.
Proof. unfold point;rewrite !(ArithmeticUniformHistoryStamp.live_ext A p q _ _ _ _ e);reflexivity. Qed.
Lemma point_ren A p V Q d n x z g H f:rename_formula f(point A p V Q d n x z g H)=
 point A(ren f p)(rn f V)(rn f Q)(rn f d)(rn f n)(rn f x)(rn f z)(rn f g)(rn f H).
Proof. unfold point;cbn[rename_formula];rewrite ArithmeticNormalHistorySyntax.history_rename,!ArithmeticUniformHistoryStamp.live_ren;reflexivity. Qed.
Lemma point_sub A p V Q d n x z g H f:subst_formula f(point A p V Q d n x z g H)=
 point A(sub f p)(st f V)(st f Q)(st f d)(st f n)(st f x)(st f z)(st f g)(st f H).
Proof. unfold point;cbn[subst_formula];rewrite ArithmeticNormalHistorySyntax.history_subst,!ArithmeticUniformHistoryStamp.live_sub;reflexivity. Qed.
Lemma line_ext A p q V Q d (e:forall i,p i=q i):line A p V Q d=line A q V Q d.
Proof.
 unfold line;assert(H:room p V=room q V)by(unfold room,rank;repeat rewrite e;reflexivity).
 rewrite H;f_equal;apply point_ext;intro i;unfold ren;rewrite e;reflexivity.
Qed.
Lemma line_ren A p V Q d f:rename_formula f(line A p V Q d)=line A(ren f p)(rn f V)(rn f Q)(rn f d).
Proof. unfold line;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,room_ren,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;f_equal;apply point_ext;intro j;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma line_sub A p V Q d f:subst_formula f(line A p V Q d)=line A(sub f p)(st f V)(st f Q)(st f d).
Proof. unfold line;rewrite ArithmeticUniversalBlocks.block_subst,room_sub,point_sub,!ArithmeticGroundHornSyntax.lifted_up;f_equal;apply point_ext;intro j;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma line_bounded A p V Q d:bounded(line A p V Q d).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point;repeat first[apply bounded_imp|apply ArithmeticNormalHistorySyntax.history_bounded|apply ArithmeticUniformHistoryStamp.live_bounded]. Qed.
Lemma inst_line A p V Q d:inst d(property A p V Q)=line A p V Q d.
Proof. unfold inst,property;rewrite line_sub,!instantiate_shift_term;apply line_ext;intro j;apply instantiate_shift_term. Qed.
Lemma next_line A p V Q:subst_formula next_subst(property A p V Q)=line A(ren S p)(shift_term V)(shift_term Q)(Succ(Var 0)).
Proof. unfold property;rewrite line_sub,!next_shift;apply line_ext;intro j;apply next_shift. Qed.
Local Ltac pick:=unfold room;ArithmeticFusedZeroSelection.pick.
Lemma grade_bound G A p d n x g (h:derives G(live A p d n x g)):derives G(Le g(rank p)).
Proof.
 eapply(ArithmeticUniformHistoryStamp.open_live G A p d n x g _ h);intros J f l b more stamped;cbn[rename_formula];rewrite ArithmeticUniformStampObservers.rank_ren.
 exact(ArithmeticRankedCompactRows.field J(ArithmeticUniformRankedNodes.pars(ren f p)) _ _ _ _ _ _ 4(and_left _ _ _ (and_left _ _ _ stamped))).
Qed.
Theorem use G A p V Q d n x z g H (all0:derives G(line A p V Q d))
 (path:derives G(hist V Q n x z d H))(actual:derives G(live A p d n x g)):derives G(live A p Zero n z g).
Proof.
 pose(sc:=and_left _ _ _ actual).
 pose(args:=fun i=>nth i[H;g;z;x;n]Zero).
 assert(fits:forall i,i<5->derives G(Le(args i)(room p V))).
 { intros [|[|[|[|[|i]]]]] hi;try lia;unfold args;cbn[nth].
   - eapply transitive;[exact(ArithmeticNormalHistoryConstructors.table_storage _ _ _ _ _ _ _ _ path)|pick].
   - eapply transitive;[exact(grade_bound _ _ _ _ _ _ _ actual)|pick].
   - eapply transitive;[exact(ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ path))|pick].
   - eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ _ Scope[n;x]1 sc))|pick].
   - eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ _ Scope[n;x]0 sc))|pick]. }
 pose proof(ArithmeticUniversalBlocks.assigned 5 G _ _ args fits all0)as row.
 rewrite point_sub,!ArithmeticLocalAssignments.assign_up in row.
 erewrite(point_ext A _ p)in row;[exact(imp_elim _ _ _ (imp_elim _ _ _ row path)actual)|intro i;apply ArithmeticLocalAssignments.assign_up].
Qed.
Definition introduce G A p V Q d
 (go:forall J f n x z g H,mv G J f->derives J(hist(rn f V)(rn f Q)n x z(rn f d)H)->
 derives J(live A(ren f p)(rn f d)n x g)->derives J(live A(ren f p)Zero n z g)):
 derives G(line A p V Q d).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply(go _ (fun j=>5+j)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0));
 [intros B w;apply under,under,ArithmeticBoundedQuantifierBlocks.push;exact w|apply under,here|apply here].
Defined.
Lemma live_inst A p d n g x:
 inst x(live A(ren S p)(shift_term d)(shift_term n)(Var 0)(shift_term g))=live A p d n x g.
Proof. unfold inst;rewrite ArithmeticUniformHistoryStamp.live_sub,!instantiate_shift_term;
 apply ArithmeticUniformHistoryStamp.live_ext;intro i;apply instantiate_shift_term. Qed.
Definition live_term G A p d n x y g (e:derives G(Eq x y))(h:derives G(live A p d n x g)):
 derives G(live A p d n y g).
Proof. pose proof(eq_subst G x y(live A(ren S p)(shift_term d)(shift_term n)(Var 0)(shift_term g)))as law.
 rewrite !live_inst in law;exact(law e h). Defined.
Definition base G A p V Q:derives G(line A p V Q Zero).
Proof. apply introduce;intros J f n x z g H m path marked.
 eapply live_term;[eapply ArithmeticNormalHistoryTraversal.digit_unique;
 [exact(ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ path)|exact(ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ path)]|exact marked].
Defined.
Definition prefix_use G A p q d n x z g (ih:derives G(line A p(q 0)(q 5)d))
 (path:derives G(ArithmeticLambdaWorkerProfile.prefix(q 0)(q 5)n x z d))
 (marked:derives G(live A p d n x g)):derives G(live A p Zero n z g).
Proof.
 eapply(ArithmeticGuardedJointHistoryReturn.open_prefix G q n x z d _ path);intros J f more H rows.
 rewrite ArithmeticUniformHistoryStamp.live_ren;eapply use;
 [pose proof(more _ ih)as h;rewrite line_ren in h;exact h|exact rows|
 pose proof(more _ marked)as h;rewrite ArithmeticUniformHistoryStamp.live_ren in h;exact h].
Defined.
Local Abbreviation pass:=ArithmeticParallelPassObservation.actual.
Definition extend G A p q d (ih:derives G(line A p(q 0)(q 5)d))
 (advance:forall J f n x y g,mv G J f->derives J(live A(ren f p)(Succ(rn f d))n x g)->
 derives J(pass(ren f q)n x y)->derives J(live A(ren f p)(rn f d)n y g)):
 derives G(line A p(q 0)(q 5)(Succ d)).
Proof.
 apply introduce;intros J f n x z g H more path marked.
 eapply(ArithmeticGuardedSweepRemainder.first J (ren f q)n x z(Succ(rn f d))(rn f d)H);
 [apply eq_reflexivity|exact path|].
 intros C j later y edge tail. rewrite ArithmeticUniformHistoryStamp.live_ren.
 eapply(prefix_use C A(ren j(ren f p))(ren j(ren f q))(rn j(rn f d))(rn j n)y(rn j z)(rn j g)).
 - pose proof(later _ (more _ ih))as h;rewrite !line_ren in h;exact h.
 - exact tail.
 - pose(m:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later).
   assert(start:derives C(live A(ren(fun i=>j(f i))p)(Succ(rn(fun i=>j(f i))d))(rn j n)(rn j x)(rn j g))).
   { pose proof(later _ marked)as h;rewrite ArithmeticUniformHistoryStamp.live_ren in h;cbn[rename_term]in h.
     rewrite <-ArithmeticEquality.rename_term_comp.
     erewrite (ArithmeticUniformHistoryStamp.live_ext A _ (ren j(ren f p)));[exact h|intro i;symmetry;apply ArithmeticEquality.rename_term_comp]. }
   assert(step0:derives C(pass(ren(fun i=>j(f i))q)(rn j n)(rn j x)y)).
   { unfold pass,ArithmeticParallelPassObservation.actual,ArithmeticParallelPassObservation.ren,ren in edge|-*;rewrite !ArithmeticEquality.rename_term_comp in edge;exact edge. }
   pose proof(advance C _ _ _ _ _ m start step0)as out.
   rewrite ArithmeticEquality.rename_term_comp.
   erewrite(ArithmeticUniformHistoryStamp.live_ext A _ (ren(fun i=>j(f i))p));[exact out|intro i;apply ArithmeticEquality.rename_term_comp].
Defined.
Definition bounded_property A p V Q limit:=Imp(Le(Var 0)(shift_term limit))(property A p V Q).
Lemma bounded_inst A p V Q limit d:inst d(bounded_property A p V Q limit)=Imp(Le d limit)(line A p V Q d).
Proof. unfold bounded_property,inst;cbn[subst_formula subst_term replace_zero];rewrite instantiate_shift_term;
 change (Imp(Le d limit)(inst d(property A p V Q))=Imp(Le d limit)(line A p V Q d));rewrite inst_line;reflexivity. Qed.
Lemma bounded_next A p V Q limit:subst_formula next_subst(bounded_property A p V Q limit)=
 Imp(Le(Succ(Var 0))(shift_term limit))(line A(ren S p)(shift_term V)(shift_term Q)(Succ(Var 0))).
Proof. unfold bounded_property;cbn[subst_formula subst_term next_subst];rewrite next_shift,next_line;reflexivity. Qed.
Definition method G A p q limit:=forall J f d n x y g,mv G J f->derives J(Le(Succ d)(rn f limit))->
 derives J(line A(ren f p)(rn f(q 0))(rn f(q 5))d)->derives J(live A(ren f p)(Succ d)n x g)->
 derives J(pass(ren f q)n x y)->derives J(live A(ren f p)d n y g).
Theorem all G A p q limit (step:method G A p q limit):derives G(All(bounded_property A p(q 0)(q 5)limit)).
Proof.
 apply induct.
 - apply bounded_imp;[constructor|apply line_bounded].
 - rewrite bounded_inst;apply imp_intro,base.
 - rewrite bounded_next;apply all_intro,imp_intro,imp_intro.
   match goal with |-derives (?cap::?prev::?L) _=>
    pose(m:=fun B(h:derives G B)=>under _ cap _ (ArithmeticSourceModelWitnesses.under_binder G prev B h));
    pose(time:=here(prev::L)cap);
    pose(ih:=imp_elim _ _ _ (under _ cap _ (here L prev))(ArithmeticCallBounds.forget_successor _ _ _ time))
   end.
   unfold property in ih.
   apply(extend _ A(ren S p)(ren S q)(Var 0)ih).
   intros J f n x y g later marked edge.
   pose(total:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m later).
   pose proof(later _ ih)as small;rewrite line_ren in small.
   pose proof(later _ time)as room0;cbn[rename_formula rename_term]in room0.
   unfold shift_term in small,room0;rewrite !ArithmeticEquality.rename_term_comp in small,room0.
   rewrite ?(ArithmeticEquality.rename_term_comp (q 5) f S) in small.
   erewrite(line_ext A _ (ren(fun i=>f(S i))p))in small;[|intro i;apply ArithmeticEquality.rename_term_comp].
   erewrite(ArithmeticUniformHistoryStamp.live_ext A _ (ren(fun i=>f(S i))p))in marked|-*;
    try(intro i;apply ArithmeticEquality.rename_term_comp).
   apply(step _ _ _ _ _ _ _ total room0 small marked).
   unfold pass,ArithmeticParallelPassObservation.actual,ren in edge|-*;rewrite !ArithmeticEquality.rename_term_comp in edge;exact edge.
Qed.
Theorem run G A p q limit d (step:method G A p q limit)(time:derives G(Le d limit)):
 derives G(line A p(q 0)(q 5)d).
Proof. pose proof(all_elim G _ d(all G A p q limit step))as h;rewrite bounded_inst in h;exact(imp_elim _ _ _ h time). Qed.
End ArithmeticDevelopedHistoryClock.
Print Assumptions ArithmeticDevelopedHistoryClock.use.
Print Assumptions ArithmeticDevelopedHistoryClock.run.
