(** The price query at an original leaf and through the registered source
    induction. Only applications use the recursive price method. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticFactTransport ArithmeticSourceModelWitnesses
 ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRegisteredInduction ArithmeticDevelopedSweepPriceQuery
 ArithmeticFusedSelectedIndexedQuery ArithmeticDevelopedFiringDecrease ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetContractum
 ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead ArithmeticSelectedStampWitness
 ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram
 ArithmeticDevelopedSourcePolicy ArithmeticUniformStampObservers ArithmeticRankedOccurrenceInduction ArithmeticDevelopedPrefixDemand
 ArithmeticDevelopedSpineSweepDemand ArithmeticDevelopedPrefixParameters ArithmeticDevelopedFiringBudget ArithmeticLiftedPassStorage
 ArithmeticDevelopedRegisteredBeta ArithmeticParallelPassObservation ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedSpineSyntax
 ArithmeticFusedSelectedIndexedActivation ArithmeticFusedSelectedPathStart ArithmeticDevelopedPrefixedSpineFrame ArithmeticSubstitutionComposition ArithmeticTreeCodes ArithmeticClauseRenaming.
Module ArithmeticDevelopedRegisteredPriceInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.TransportLift.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation grid:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation model:=ArithmeticCheckerFacts.model. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation entry:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation query:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation motive:=ArithmeticDevelopedSweepPriceQuery.motive.
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation wire:=ArithmeticFusedSelectedQueryPolicy.wire.
Local Abbreviation pass:=ArithmeticLiftedPassStorage.fields. Local Abbreviation config:=ArithmeticDevelopedRegisteredInduction.config.
Local Abbreviation observer:=ArithmeticDevelopedPrefixDemand.observer. Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Lemma at_sweep G X Z P w Q U0 D V C oh th (s:fs) p n t U l u m g h raw label q y c
 (auth:derives G(grant X Z P w Q U0 D V C oh th))(level:derives G(Eq n(w 3)))
 (reg:derives G(entry X Z P w s t l u m U g h))
 (first:bd G p(s 4)u m)(last:bd G p n raw label)(past:derives G(path p(key(s 4)u m)(key n raw label)))
 (nonapp:derives G(Not(shape false t)))(tables:derives G(grid q))(step:derives G(seen q n raw label y c))
 (syntax:derives G(model(q 3)(q 2)(Succ(q 3))))(machine:derives G(models p)):
 derives G(query(obs X)(s 0)(s 1)p n U raw label(pair y c)).
Proof.
 eapply ArithmeticDevelopedSweepPriceQuery.introduce;intros J f y0 b0 A B a i b j ann body more ey eb fired product prices keep.
 eapply(ArithmeticDevelopedRegisteredLeaf.at_prices J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U0)(rn f D)(rn f V)(rn f C)(rn f oh)(rn f th)
 (rr f s)(rr f p)(rn f n)(rn f t)(rn f U)(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)(rn f raw)(rn f label)(rr f q)y0 b0 ann body A B a i b j).
 - lift more auth ArithmeticDevelopedFiringDecrease.facts_ren.
 - exact(more _ level).
 - unfold entry in reg;lift more reg ArithmeticFusedSelectedIndexedQuery.contents_ren.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more first).
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more last).
 - pose proof(more _ past)as v;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in v;exact v.
 - pose proof(more _ nonapp)as v;unfold Not in v;cbn[rename_formula]in v;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in v;exact v.
 - unfold grid in tables;lift more tables ArithmeticLiftedPassProgram.model_ren.
 - pose proof(more _ step)as v;unfold seen in v;rewrite ArithmeticLiftedPassProgram.fact_ren in v.
   eapply ArithmeticFactTransport.transport;[|exact v];repeat first[split|apply eq_reflexivity|assumption|exact tt].
 - exact fired.
 - lift more machine ArithmeticUniformStampObservers.models_ren.
 - exact keep.
 - exact product.
 - exact prices.
 - lift more syntax ArithmeticCheckerFacts.model_rename.
Qed.
Local Abbreviation leaf:=ArithmeticDevelopedRegisteredInduction.leaf.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
(** A leaf method sees the registered source and the two endpoints of the
    actual physical prefix in one context extension. *)
Definition leaf_method G R X Z P w (s:fs) p n:=forall I g z t T l u a grade flag F L y b,
 mv G I g->(forall j,env z j=Var(g j))->
 derives I(entry(rx g X)(rn g Z)(rp g P)(rr g w)(rr g s)t l u a T grade flag)->
 bd I(rr g p)(rn g(s 4))u a->bd I(rr g p)(rn g n)F L->
 derives I(path(rr g p)(key(rn g(s 4))u a)(key(rn g n)F L))->
 derives I(Not(shape false t))->derives I(seen(rr g(pass p))(rn g n)F L y b)->
 derives I(ArithmeticDevelopedSpineSweepDemand.result R z t T l F L y b).
Lemma leaf_from G R X Z P w s p n (go:leaf_method G R X Z P w s p n):
 leaf G R X Z P w s(config X Z w p s n).
Proof.
 intros J f z Y ext eq ey t T l u a grade flag reg;subst Y;apply imp_intro.
 match goal with |-derives (?H::?K) _=>pose(J0:=H::K);pose(nonapp:=here K H);pose(ext0:=fun B(v:derives G B)=>under K H _ (ext _ v));pose(reg0:=under K H _ reg)end.
 eapply ArithmeticDevelopedPrefixDemand.introduce_at;intros K h F L move start stop prior.
 eapply ArithmeticDevelopedSpineSweepDemand.introduce;intros I v y b top physical.
 pose(h1:=fun i=>v(h i));pose(g:=fun i=>h1(f i)).
 pose(advance:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ move top).
 pose(both:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ ext0 advance).
 pose(agree:=ArithmeticDevelopedPrefixParameters.after_ren(ArithmeticDevelopedFiringBudget.settings X Z w p s)p(pass p)(s 4)n f z h v eq).
 pose proof(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ top start)as sb.
 pose proof(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ top stop)as db.
 change(bd I(observer(rr v(rr h z)))(rn v(rn h(z 31)))(rn v(rn h u))(rn v(rn h a)))in sb.
 change(bd I(observer(rr v(rr h z)))(rn v(rn h(z 30)))(rn v F)(rn v L))in db.
 rewrite(ArithmeticDevelopedPrefixParameters.bounds_eq _ _ _ _ _ _ agree),(eq 31),!rename_term_comp in sb.
 rewrite(ArithmeticDevelopedPrefixParameters.bounds_eq _ _ _ _ _ _ agree),(eq 30),!rename_term_comp in db.
 pose proof(top _ prior)as hist;rewrite ArithmeticDevelopedPrefixedSpineFrame.path_ren in hist.
 change(derives I(path(observer(rr v(rr h z)))(key(rn v(rn h(z 31)))(rn v(rn h u))(rn v(rn h a)))(key(rn v(rn h(z 30)))(rn v F)(rn v L))))in hist.
 rewrite(ArithmeticDevelopedPrefixParameters.path_eq _ _ _ _ agree),(eq 31),(eq 30),!rename_term_comp in hist.
 change(derives I(ArithmeticLiftedPassProgram.fact(rn v(rn h(z 25)))(rn v(rn h(z 24)))(rn v(rn h(z 30)))(rn v F)(rn v L)y b))in physical.
 rewrite(eq 25),(eq 24),(eq 30),!rename_term_comp in physical.
 assert(vars:forall j,env(rr v(rr h z))j=Var(g j)).
 { intro j;unfold env,rr;rewrite eq;change(rn v(rn h(rn f(env(wire(config X Z w p s n))j)))=Var(g j)).
   rewrite ArithmeticFusedSelectedQueryPolicy.own_variable;reflexivity. }
 pose proof(advance _ reg0)as reg1;unfold entry in reg1;rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren,ArithmeticSelectedStampWitness.ren_comp,ArithmeticFusedSelectedPathStart.rp_comp,rename_term_comp in reg1.
 rewrite(ArithmeticFusedSelectedIndexedActivation.env _ _ _ (rr h1(rr f w))(rr g w) _ _ _ _ _ _ _ _ _ _ _ _ _ (fun j=>rename_term_comp(w j)h1 f))in reg1.
 unfold rr in reg1;repeat rewrite rename_term_comp in reg1.
 pose proof(advance _ nonapp)as na;change(derives I(Not(rename_formula h1(shape false t))))in na;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in na.
 rewrite !rename_term_comp.
 exact(go I g(rr v(rr h z))(rn h1 t)(rn h1 T)(rn h1 l)(rn h1 u)(rn h1 a)(rn h1 grade)(rn h1 flag)(rn v F)(rn v L)y b both vars reg1 sb db hist na physical).
Qed.
Theorem leaves G X Z P w Q U D V C oh th (s:fs) p q n
 (auth:derives G(grant X Z P w Q U D V C oh th))(level:derives G(Eq n(w 3)))
 (machine:derives G(models p))(store:derives G(ready p q))(syntax:derives G(frame q)):
 leaf G(motive(obs X)(s 0)(s 1)p n)X Z P w s(config X Z w p s n).
Proof.
 apply leaf_from;intros I g z t T l u a grade flag F L y b more vars reg src dst hist na physical.
 rewrite(ArithmeticDevelopedSweepPriceQuery.evaluated _ _ _ _ _ _ g _ _ _ _ _ _ _ vars).
 eapply(at_sweep I(rx g X)(rn g Z)(rp g P)(rr g w)(rn g Q)(rn g U)(rn g D)(rn g V)(rn g C)(rn g oh)(rn g th)
  (rr g s)(rr g p)(rn g n)t T l u a grade flag F L(rr g(pass p))y b).
 - lift more auth ArithmeticDevelopedFiringDecrease.facts_ren.
 - exact(more _ level).
 - exact reg.
 - exact src.
 - exact dst.
 - exact hist.
 - exact na.
 - pose(tab:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store)));unfold grid in tab;lift more tab ArithmeticLiftedPassProgram.model_ren.
 - exact physical.
 - pose(raw:=ArithmeticDevelopedRegisteredBeta.raw_table _ _ _ store syntax);lift more raw ArithmeticCheckerFacts.model_rename.
 - lift more machine ArithmeticUniformStampObservers.models_ren.
Qed.
Theorem at_entry G X Z P w Q U D V C oh th (s:fs) p q n t T l u a g h F L y b
 (M:=motive(obs X)(s 0)(s 1)p n)(e:=config X Z w p s n)
 (paid:derives G(grant X Z P w Q U D V C oh th))(registered:derives G(entry X Z P w s t l u a T g h))
 (level:derives G(Eq n(w 3)))(mp:derives G(models p))(store:derives G(ready p q))(syntax:derives G(frame q))
 (src:bd G p(s 4)u a)(dst:bd G p n F L)(past:derives G(ArithmeticDevelopedPrefixDemand.path(wire e)u a F L))
 (edge:derives G(ArithmeticDevelopedSpineSweepDemand.edge(wire e)F L y b))
 (apps:ArithmeticDevelopedRegisteredInduction.algebra G M X Z P w s e):derives G(query(obs X)(s 0)(s 1)p n T F L(pair y b)).
Proof.
 pose(base:=leaves G X Z P w Q U D V C oh th s p q n paid level mp store syntax).
 pose(tab:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store))).
 pose(raw:=ArithmeticDevelopedRegisteredBeta.raw_table _ _ _ store syntax).
 eapply or_elim;[exact(classical G(shape false t))| |].
 - match goal with |-derives (?H::?K) _=>pose(J:=H::K)end.
   assert(go:ArithmeticDevelopedRegisteredInduction.algebra J M X Z P w s e).
   { intros K j z Y ext;apply(apps K j z Y);intros B v0;apply ext,under;exact v0. }
   assert(leaf0:leaf J M X Z P w s e).
   { intros K j z Y ext;apply(base K j z Y);intros B v0;apply ext,under;exact v0. }
   assert(start:bd J p(s 4)u a)by(destruct src as [[hn ht] hl];repeat split;apply under;assumption).
   assert(stop:bd J p n F L)by(destruct dst as [[hn ht] hl];repeat split;apply under;assumption).
   pose(out:=ArithmeticDevelopedRegisteredInduction.at_entry J X Z P w Q U D V C oh th s p q n t T l u a g h F L y b M
    (under _ _ _ paid)(under _ _ _ registered)(here G(shape false t))(under _ _ _ mp)(under _ _ _ store)start stop(under _ _ _ past)(under _ _ _ edge)leaf0 go).
   unfold M in out;rewrite(ArithmeticDevelopedSweepPriceQuery.evaluated _ _ _ _ _ _ (fun j=>j) _ _ _ _ _ _ _ (ArithmeticFusedSelectedQueryPolicy.own_variable e)) in out.
   assert(pm:ArithmeticHereditaryNormalSetup.rename_parameters(fun j=>j)(obs X)=obs X)by(unfold ArithmeticHereditaryNormalSetup.rename_parameters;transitivity(ArithmeticHereditaryNormalSetup.map_parameters(fun x=>x)(obs X));[apply ArithmeticHereditaryNormalSetup.map_parameters_ext,ArithmeticClauseRenaming.term_identity|apply ArithmeticHereditaryNormalSetup.map_parameters_identity]).
   rewrite pm,!ArithmeticClauseRenaming.term_identity in out.
   rewrite(ArithmeticDevelopedSweepPriceQuery.query_ext _ _ _ _ p _ _ _ _ _ (fun j=>ArithmeticClauseRenaming.term_identity(p j)))in out;exact out.
 - match goal with |-derives (?H::?K) _=>pose(J:=H::K)end.
   eapply(at_sweep J X Z P w Q U D V C oh th s p n t T l u a g h F L(pass p)y b).
   + apply under;exact paid.
   + apply under;exact level.
   + apply under;exact registered.
   + destruct src as [[hn ht] hl];repeat split;apply under;assumption.
   + destruct dst as [[hn ht] hl];repeat split;apply under;assumption.
   + apply under;rewrite <-(ArithmeticDevelopedPrefixParameters.path_eq (observer(wire e))p _ _ (ArithmeticDevelopedPrefixParameters.same_inputs (ArithmeticDevelopedFiringBudget.settings X Z w p s)p(pass p)(s 4)n));exact past.
   + apply here.
   + apply under;exact tab.
   + apply under;exact edge.
   + apply under;exact raw.
   + apply under;exact mp.
Qed.
End ArithmeticDevelopedRegisteredPriceInduction.
Print Assumptions ArithmeticDevelopedRegisteredPriceInduction.at_sweep.
Print Assumptions ArithmeticDevelopedRegisteredPriceInduction.leaves.
Print Assumptions ArithmeticDevelopedRegisteredPriceInduction.at_entry.
