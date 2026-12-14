(** Source induction at a registered call. Each recursive case receives
    both children's original entries and their results on the two actual
    sweeps. The original path and selection are reconstructed at each
    child inside the bounded induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable
 ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineDeclaration
 ArithmeticDevelopedPrefixDemand ArithmeticDevelopedSpineSweepDemand ArithmeticDevelopedPhysicalSpineFold ArithmeticDevelopedPrefixedSpineFrame
 ArithmeticUniformStampObservers ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticDevelopedOffsetContractum ArithmeticDevelopedOffsetInduction.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedPhysicalSpineReturn ArithmeticLiftedPassCases ArithmeticLiftedPassAgreementNodes.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedOperandInduction ArithmeticDevelopedOperandAncestry
 ArithmeticDevelopedPrefixedSelection ArithmeticDevelopedFiringBudget ArithmeticDevelopedPrefixParameters ArithmeticDevelopedFiringDecrease
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedIndexedPath
 ArithmeticFusedSelectedIndexedQuery ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy ArithmeticSelectedStampViews ArithmeticSelectedStampProgram
 ArithmeticSelectedStampStorage ArithmeticSubstitutionComposition ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticOffsetSubstitutionSetup
 ArithmeticLiftedPassStorage ArithmeticFusedOccurrenceCopySpineFrame ArithmeticRankedRedexProgram.
Module ArithmeticDevelopedRegisteredInduction.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectGet.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation fs:=(nat->term). Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation lab:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation record0:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation visit:=ArithmeticDevelopedOperandAncestry.visit. Local Abbreviation source_route:=ArithmeticDevelopedOperandAncestry.for_source.
Local Abbreviation below:=ArithmeticDevelopedOperandAncestry.below. Local Abbreviation app_head:=ArithmeticFusedSelectedSpineSyntax.app_head.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation wire:=ArithmeticFusedSelectedQueryPolicy.wire. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Definition config X Z (w p s:fs) m:=ArithmeticDevelopedPrefixParameters.settings(ArithmeticDevelopedFiringBudget.settings X Z w p s)p(ArithmeticLiftedPassStorage.fields p)(s 4)m.
Local Abbreviation inputs:=(ArithmeticDevelopedPrefixedSelection.inputs true false). Local Abbreviation qualified:=(ArithmeticDevelopedPrefixedSelection.qualified true false).
Local Abbreviation term_at:=ArithmeticDevelopedOperandAncestry.at_node. Local Abbreviation guard_at:=ArithmeticDevelopedPrefixedSelection.guarded_node.
Local Abbreviation selected:=ArithmeticSelectedStampStorage.sel. Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node.
Local Abbreviation frame:=ArithmeticFusedOccurrenceCopySpineFrame.frame. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Local Abbreviation demand:=ArithmeticDevelopedPrefixDemand.demand_at. Local Abbreviation motive:=ArithmeticDevelopedPrefixDemand.motive_at.
Local Abbreviation observer:=ArithmeticDevelopedPrefixDemand.observer. Local Abbreviation grid:=ArithmeticDevelopedSpineSweepDemand.grid.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedPrefixDemand.path.
Local Abbreviation edge:=ArithmeticDevelopedSpineSweepDemand.edge. Local Abbreviation result:=ArithmeticDevelopedSpineSweepDemand.result.
Local Abbreviation join:=ArithmeticDevelopedOperandInduction.at_children. Local Abbreviation mark:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Lemma at_frame G X Z P w s p m top J g z Y f x T o uf ux bl br
 (e:=config X Z w p s m)(route:=below(source_route X w(s 2))top)
 (same:forall i,z i=rn g(wire e i))(ey:Y=rx g X)
 (parent:derives J(inputs(Some route)(w 7)z(app f x)T(lab o)))(fr:node J Y z f x T o uf ux bl br)
 (Q U D V C oh th:term)(paid:derives G(grant X Z P w Q U D V C oh th))(here0:derives G(anchor X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))
 (ext:mv G J g):
 derives J(And(record0 Y(rn g Z)(rp g P)(rr g w)(rr g s)f(o 10)uf bl(pi(o 0)(o 1))(o 9)(o 11))
              (record0 Y(rn g Z)(rp g P)(rr g w)(rr g s)x(o 12)ux br(o 0)(o 3)(o 13))).
Proof.
 subst Y;pose(w1:=rr g w);pose(s1:=rr g s);pose(Y:=rx g X).
 pose proof(ext _ paid)as auth;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in auth.
 pose proof(ext _ here0)as loc;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in loc.
 pose proof(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ parent)))as reached.
 change(derives J(visit(ArithmeticDevelopedOperandAncestry.applied route z)(z 2)(app f x)(lab o)))in reached.
 rewrite(ArithmeticDevelopedOperandAncestry.at_env route e g z same),(same 2)in reached.
 pose proof(and_left _ _ _ (and_right _ _ _ parent))as lexical;unfold ArithmeticDevelopedPrefixedSelection.lexical in lexical.
 assert(vars:forall i,ArithmeticFusedSelectedQueryPolicy.env z i=Var(g i)).
 { intro i;unfold ArithmeticFusedSelectedQueryPolicy.env;rewrite same;change(rn g(ArithmeticFusedSelectedQueryPolicy.env(wire e)i)=Var(g i));rewrite ArithmeticFusedSelectedQueryPolicy.own_variable;reflexivity. }
 rewrite(subst_term_ext(w 7)_ _ vars),ArithmeticSubstitutionComposition.term_variables,(same 22),(same 23),(same 1),(same 3)in lexical.
 eapply(ArithmeticDevelopedRegisteredChildren.both J Y(rn g Z)(rp g P)w1(rn g Q)(rn g U)(rn g D)(rn g V)(rn g C)(rn g oh)(rn g th)s1 f x T o uf ux bl br auth loc);[exact reached|exact lexical|].
 destruct fr as [origin fn arg left0 right0 stored copied];constructor.
 - rewrite(same 1),(same 2)in origin;exact origin.
 - rewrite(same 0),(same 1),(same 2)in fn;exact fn.
 - rewrite(same 0),(same 1),(same 2)in arg;exact arg.
 - unfold ArithmeticOccurrenceCopyDescent.move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,mark in left0;cbn[Nat.add]in left0;repeat rewrite same in left0;exact left0.
 - unfold ArithmeticOccurrenceCopyDescent.move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,mark in right0;cbn[Nat.add]in right0;repeat rewrite same in right0;exact right0.
 - rewrite(same 0),(same 1),(same 2)in stored;exact stored.
 - unfold ArithmeticOccurrenceCopyDescent.move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,mark in copied;cbn[Nat.add]in copied;repeat rewrite same in copied;exact copied.
Qed.
Definition leaf G R X Z P w s e:=forall J g z Y,mv G J g->(forall i,z i=rn g(wire e i))->Y=rx g X->
 forall t T l u a grade flag,derives J(record0 Y(rn g Z)(rp g P)(rr g w)(rr g s)t l u a T grade flag)->
 derives J(Imp(Not(app_head t))(demand R z t T l u a)).
Definition algebra G R X Z P w s e:=forall J g z Y,mv G J g->(forall i,z i=rn g(wire e i))->Y=rx g X->
 forall f x T o uf ux bl br,node J Y z f x T o uf ux bl br->
 derives J(And(record0 Y(rn g Z)(rp g P)(rr g w)(rr g s)f(o 10)uf bl(pi(o 0)(o 1))(o 9)(o 11))
              (record0 Y(rn g Z)(rp g P)(rr g w)(rr g s)x(o 12)ux br(o 0)(o 3)(o 13)))->join J R z f x T o uf ux bl br.
Lemma enable G e route grade t T l u a R
 (ih:derives G(Imp(app_head t)(test(qualified(Some route)grade(motive R))e Zero t T l u a)))
 (allowed:derives G(inputs(Some route)grade e t T l)):
 derives G(Imp(app_head t)(demand R e t T l u a)).
Proof.
 apply imp_intro.
 exact(ArithmeticDevelopedPrefixedSelection.require _ true false (Some route) grade e Zero t T l u a (motive R)
   (imp_elim _ _ _ (under _ _ _ ih)(here G (app_head t)))(under _ _ _ allowed)).
Qed.
Lemma right_input G e route grade f x T o W V J g z (ext:mv G J g)(eq:forall i,z i=rn g(wire e i))
 (support:derives G(ArithmeticDevelopedOperandAncestry.supports route))(table:ArithmeticDevelopedPrefixedSelection.support true G(wire e 23)(wire e 22)W V)
 (parent:derives J(inputs(Some route)grade z(app f x)T(lab o))):derives J(inputs(Some route)grade z x(o 0)(o 12)).
Proof.
 pose proof(ext _ table)as m;rewrite ArithmeticSelectedStampProgram.model_rename,<-(eq 23),<-(eq 22)in m.
 pose proof(ext _ support)as bank;rewrite ArithmeticDevelopedOperandAncestry.supports_ren,<-(ArithmeticDevelopedOperandAncestry.at_env route e g z eq)in bank.
 pose(both:=and_right _ _ _ parent);pose(reached:=and_right _ _ _ both).
 pose(signed:=ArithmeticSelectedStampViews.application J(z 23)(z 22)(rn g W)(rn g V)(z 1)(z 3)f x(o 10)(o 12)(o 5)(subst_term(ArithmeticFusedSelectedQueryPolicy.env z)grade)m(and_left _ _ _ both)).
 apply and_intro;[apply eq_reflexivity|apply and_intro;[exact(and_right _ _ _ signed)|apply and_intro]].
 - exact(ArithmeticDevelopedOperandAncestry.child J _ (z 2)f x(o 5)(o 10)(o 12)true(and_left _ _ _ reached)bank).
 - eapply ArithmeticOrderDeductions.transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.second_bound J TApp f x))|exact(and_right _ _ _ reached)].
Qed.
Theorem at_entry G X Z P w Q U D V C oh th (s:fs) p q m t T l u a g h F L y b R
 (e:=config X Z w p s m)(route:=below(source_route X w(s 2))t)
 (paid:derives G(grant X Z P w Q U D V C oh th))(registered:derives G(record0 X Z P w s t l u a T g h))
 (hd:derives G(app_head t))(mp:derives G(models p))(ready:derives G(ArithmeticLiftedPassStorage.ready p q))
 (src:bounds G p(s 4)u a)(dst:bounds G p m F L)(past:derives G(path(wire e)u a F L))(pass:derives G(edge(wire e)F L y b))
 (leaves:leaf G R X Z P w s e)(apps:algebra G R X Z P w s e):derives G(result R(wire e)t T l F L y b).
Proof.
 pose(pos:=and_right _ _ _ (and_left _ _ _ registered));pose(loc:=and_left _ _ _ pos).
 pose(sig:=and_left _ _ _ (and_right _ _ _ registered));pose(ty:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ registered))).
 assert(charts:derives G(ArithmeticDevelopedSourceChecks.models X w))by get paid.
 pose(bank:=ArithmeticDevelopedOperandAncestry.from_grant G X Z P w Q U D V C oh th(s 2)paid).
 pose(W:=syntax_bound(obs X));pose(V0:=syntax_table(obs X)).
 pose(table:=and_left _ _ _ (and_right _ _ _ charts));pose(tabs:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 pose(A:=qualified(Some route)(w 7)(motive R)).
 assert(methods:ArithmeticFusedOccurrenceCopySpineFold.child_rows G A X(wire e)).
 { intros J j z Y more eq ey f x T0 o uf ux bl br fr recF recX.
   apply ArithmeticDevelopedPrefixedSelection.introduce.
   match goal with |-derives (?H::?K) _=>pose(J1:=H::K);pose(ext:=fun B(v:derives G B)=>under K H _ (more _ v));
    pose(frame0:=ArithmeticFusedOccurrenceCopySpineFold.weaken J H Y z f x T0 o uf ux bl br fr);pose(here1:=here K H)end.
   pose(entries:=at_frame G X Z P w s p m t J1 j z Y f x T0 o uf ux bl br eq ey here1 frame0 Q U D V C oh th paid loc ext).
   pose(lf:=ArithmeticDevelopedPrefixedSelection.left_input true false(Some route)(w 7) G J1 j e z W V0 f x T0 o ext eq table bank here1).
   pose(rt:=right_input G e route(w 7)f x T0 o W V0 J1 j z ext eq bank table here1).
   assert(m1:derives J1(models(observer z))).
   { pose proof(ext _ mp)as h1;rewrite ArithmeticUniformStampObservers.models_ren in h1;unfold models,ArithmeticUniformStampObservers.ceiling_size,ArithmeticUniformStampObservers.guard_size,ArithmeticUniformStampObservers.rank_size,observer,rr in h1|-*;repeat rewrite eq;exact h1. }
   assert(ts:derives J1(tables(grid z))).
   { pose proof(ext _ tabs)as h1;unfold tables in h1|-*;rewrite ArithmeticLiftedPassProgram.model_ren in h1;unfold grid;repeat rewrite eq;exact h1. }
   eapply(ArithmeticDevelopedOperandInduction.assemble J1 R z f x T0 o uf ux bl br m1 ts).
   - eapply ArithmeticDevelopedOperandInduction.decide;[exact(enable J1 z route(w 7)f(pi(o 0)(o 1))(o 10)uf bl R(under _ _ _ recF)lf)|
     exact(leaves J1 j z Y ext eq ey _ _ _ _ _ _ _ (and_left _ _ _ entries))].
   - eapply ArithmeticDevelopedOperandInduction.decide;[exact(enable J1 z route(w 7)x(o 0)(o 12)ux br R(under _ _ _ recX)rt)|
     exact(leaves J1 j z Y ext eq ey _ _ _ _ _ _ _ (and_right _ _ _ entries))].
   - exact(apps J1 j z Y ext eq ey f x T0 o uf ux bl br frame0 entries). }
 pose(rows:=ArithmeticFusedOccurrenceCopySpineFold.through_children G A X(wire e)t T l u a ltac:(get paid)ltac:(get paid)(and_right _ _ _ (and_right _ _ _ charts))methods hd sig(and_right _ _ _ (and_right _ _ _ pos))).
 assert(on:derives G(inputs(Some route)(w 7)(wire e)t T l)).
 { apply and_intro;[apply eq_reflexivity|apply and_intro].
   - unfold ArithmeticDevelopedPrefixedSelection.lexical;rewrite(subst_term_ext(w 7)_ Var(ArithmeticFusedSelectedQueryPolicy.own_variable e)),subst_term_identity;exact(and_left _ _ _ (and_right _ _ _ pos)).
   - change(derives G(term_at route(wire e)t l));unfold term_at;rewrite ArithmeticDevelopedOperandAncestry.own.
     apply and_intro;[apply and_intro;[exact(ArithmeticFusedSelectedIndexedPath.pays _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos ty)|exact(and_left _ _ _ (and_left _ _ _ registered))]|apply ArithmeticOrderDeductions.reflexive]. }
 pose(request:=ArithmeticDevelopedPrefixedSelection.require G true false(Some route)(w 7)(wire e)Zero t T l u a(motive R)rows on).
 exact(ArithmeticDevelopedSpineSweepDemand.use G R(wire e)t T l F L y b(ArithmeticDevelopedPrefixDemand.use_at G R(wire e)t T l u a F L request src dst past)pass).
Qed.
End ArithmeticDevelopedRegisteredInduction.
Print Assumptions ArithmeticDevelopedRegisteredInduction.at_entry.
