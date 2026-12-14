(** Structural induction for one sweep in its actual arithmetic context.
    A constructor receives the same table and clock throughout descent,
    so the preceding all-history result remains available at beta sites. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformSweepWitness ArithmeticUniformSweepSite ArithmeticUniformSweepInduction ArithmeticUniformSweepLeaves ArithmeticUniformSweepBinary ArithmeticUniformSweepProvenance ArithmeticParallelPassObservation ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticUniformSweep ArithmeticUniformHistoryStamp ArithmeticDevelopedHistoryClock ArithmeticSourceStageSelection ArithmeticCallBounds.
Module ArithmeticDevelopedClockedSweep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformSweepSite.ArithmeticUniformSweepSite.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation conf:=ArithmeticUniformSweepInduction.config.
Local Abbreviation fixed:=ArithmeticUniformSweepInduction.fixed.
Local Abbreviation pass:=ArithmeticUniformSweepInduction.pass.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation tracked:=ArithmeticUniformSweepWitness.tracked.
Local Abbreviation output:=ArithmeticUniformSweepWitness.output.
Local Abbreviation scope:=ArithmeticUniformSweepInduction.scope.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation action:=ArithmeticUniformSweepInduction.action.
Local Abbreviation motive:=ArithmeticUniformSweepInduction.motive.
Local Abbreviation mapped:=ArithmeticRankedOccurrenceInduction.mapped.
Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Definition sites G A root:=forall J f e k s u,ext G J f->(forall i,e i=rn f(root i))->
 site J A(fixed e)(pass e)(e 4)k s u->mapped J(motive A)k e s->derives J(answer A(fixed e)(e 4)k s u).
Lemma later G A root J f root1 (law:sites G A root)(more:ext G J f)(eq0:forall i,root1 i=rn f(root i)):sites J A root1.
Proof.
 intros L j e k s u next coords view kids.
 eapply(law L(fun i=>j(f i))e k s u(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next));[|exact view|exact kids].
 intro i;rewrite coords,eq0;apply rename_term_comp.
Qed.
Lemma config_ren p q d f i:conf(ren f p)(ren f q)(rn f d)i=rn f(conf p q d i).
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]];try reflexivity;symmetry;apply ArithmeticUniformStampObservers.rank_ren. Qed.
Theorem literal G A e (laws:sites G A e) (Z:ArithmeticUniformSweep.aligned e) (U:derives G (supplied (fixed e) (pass e) (e 4))) (B:derives G (allowed A (fixed e) (pass e))):ArithmeticUniformSweepInduction.literal G A e.
Proof.
 intros k s C D IH;apply ArithmeticUniformSweepInduction.build;intros K f m u I.
 rewrite ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename in I|-*.
 eapply (laws K f(ren f e)k(ren f s)u m ltac:(reflexivity));[constructor|exact (ArithmeticUniformSweep.mapped_up _ _ _ _ _ _ _ m IH)].
 - pose proof (m _ U) as H;rewrite supplied_ren in H;exact H.
 - pose proof (m _ B) as H;rewrite allowed_ren in H;exact H.
 - exact (ArithmeticUniformSweep.data_up G (fixed e) k s K f m (ArithmeticUniformSweep.data_in G e k s Z D)).
 - destruct k as [[]|[]|[]];exact (m _ C).
 - eapply and_left;exact I.
 - eapply and_left;eapply and_left;eapply and_right;exact I.
 - eapply and_right;eapply and_left;eapply and_right;exact I.
 - eapply and_left;do 2 eapply and_right;exact I.
 - do 3 eapply and_right;exact I.
Qed.
Lemma tracked_step G A p q d n t l g h u (laws:sites G A(conf p q d)) (U:derives G (supplied p q d)) (B:derives G (allowed A p q)) (T:derives G (tracked A p (Succ d) n t l g h)) (N:derives G (scope p n t)) (O:derives G (obs q n t u)):
 derives G (output A p d n t l g h u).
Proof.
 pose (e:=conf p q d);rewrite <-(ArithmeticUniformSweepWitness.output_ext A (fixed e) p d n t l g h u (ArithmeticUniformSweep.fixed_slot p q d)).
 eapply (ArithmeticUniformSweepInduction.run G A e (Succ d) n t l g h u).
 - eapply and_left;eapply and_right;eapply and_left;exact U.
 - intros K f m;eapply literal;[exact(later G A e K f(ren f e)laws m ltac:(reflexivity))|apply ArithmeticUniformSweep.align_ren,ArithmeticUniformSweep.configured|pose proof (m _ U) as M;rewrite supplied_ren in M;exact M|].
   pose proof (m _ B) as M;rewrite allowed_ren in M;unfold allowed in M|-*;eapply eq_rect;[exact M|];apply ArithmeticRankedOccurrenceInduction.test_ext;intros [|[|[|[|[|[|[|[|i]]]]]]]];try reflexivity;unfold settings,ren,fixed,e,conf;cbn;rewrite Nat.sub_0_r;reflexivity.
 - eapply and_left;eapply and_left;exact T.
 - apply and_intro;[apply eq_reflexivity|apply and_intro;[rewrite (ArithmeticUniformSweepWitness.tracked_ext A (fixed e) p _ _ _ _ _ _ (ArithmeticUniformSweep.fixed_slot p q d));exact T|apply and_intro;[exact N|exact O]]].
Qed.
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live.
Theorem one G A p q d n x y g (choose:sites G A(conf p q d))
 (fund:derives G(supplied p q d))(permit:derives G(allowed A p q))
 (marked:derives G(live A p(Succ d)n x g))(edge:derives G(ArithmeticParallelPassObservation.actual q n x y)):
 derives G(live A p d n y g).
Proof.
 eapply(ArithmeticUniformHistoryStamp.open_live _ _ _ _ _ _ _ _ marked);intros J f l h more input.
 rewrite ArithmeticUniformHistoryStamp.live_ren.
 pose proof(more _ fund)as cash;rewrite supplied_ren in cash.
 pose proof(more _ permit)as ok0;rewrite allowed_ren in ok0.
 pose proof(more _ edge)as ed;rewrite ArithmeticParallelPassObservation.actual_rename in ed.
 pose proof(more _ (and_left _ _ _ marked))as sc;unfold scope in sc;rewrite ArithmeticCheckerFacts.fact_rename in sc.
 pose(law:=later G A(conf p q d)J f(conf(ren f p)(ren f q)(rn f d))choose more(config_ren p q d f)).
 pose(ob:=or_right _ _ _ ed:derives J(obs(ren f q)(rn f n)(rn f x)(rn f y))).
 eapply ArithmeticUniformHistoryStamp.from_output;[exact(destination _ _ _ _ _ _ _ cash sc ob)|].
 exact(tracked_step _ _ _ _ _ _ _ _ _ _ _ law cash ok0 input sc ob).
Qed.
Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line.
Definition constructors G A p q limit:=forall J f d,ext G J f->derives J(Le(Succ d)(rn f limit))->
 derives J(line A(ren f p)(rn f(q 0))(rn f(q 5))d)->sites J A(conf(ren f p)(ren f q)d).
Theorem histories G A p q limit d (fund:derives G(supplied p q limit))(permit:derives G(allowed A p q))
 (choose:constructors G A p q limit)(within:derives G(Le d limit)):derives G(line A p(q 0)(q 5)d).
Proof.
 eapply(ArithmeticDevelopedHistoryClock.run G A p q limit d);[|exact within].
 intros J f prior n x y g more time smaller marked edge.
 pose proof(more _ fund)as cash;rewrite supplied_ren in cash.
 apply(one J A(ren f p)(ren f q)prior n x y g(choose J f prior more time smaller));[|pose proof(more _ permit)as en;rewrite allowed_ren in en;exact en|exact marked|exact edge].
 apply and_intro;[exact(and_left _ _ _ cash)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ cash))|apply and_intro;[|do 3 eapply and_right;exact cash]]].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact time|eapply and_left;do 2 eapply and_right;exact cash].
Qed.
End ArithmeticDevelopedClockedSweep.
Print Assumptions ArithmeticDevelopedClockedSweep.histories.
