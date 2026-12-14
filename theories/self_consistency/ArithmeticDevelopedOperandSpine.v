(** Re-enter the original operator spine of the registered right operand
    when its own physical sweep produces a lambda. The operand's original
    classifier can be arbitrary at entry to the spine. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticDigitBounds ArithmeticHereditaryNormalSetup
 ArithmeticDevelopedPrefixedSelection ArithmeticDevelopedPrefixParameters ArithmeticDevelopedFiringBudget ArithmeticDevelopedFiringAfterOffsets
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceChecks ArithmeticDevelopedInertPath ArithmeticDevelopedOperandAncestry
 ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedIndexedPath ArithmeticFusedSelectedApplication ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedQueryPolicy
 ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedPrefixDemand
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopySpineDemand ArithmeticSelectedStampWitness ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticUniformStampObservers.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticRankedRedexProgram
 ArithmeticFusedSelectedTypedMark ArithmeticOriginalApplicationOccurrences ArithmeticOccurrenceCopyDescent ArithmeticSelectedStampProgram ArithmeticSelectedStampStorage ArithmeticDevelopedFiringDecrease ArithmeticSourceModelWitnesses ArithmeticOffsetSubstitutionSetup
 ArithmeticSubstitutionComposition ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDevelopedSpineSweepDemand.
Module ArithmeticDevelopedOperandSpine.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectGet.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation root:=ArithmeticDevelopedFiringAfterOffsets.right_entry. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation wire:=ArithmeticFusedSelectedQueryPolicy.wire. Local Abbreviation config:=ArithmeticDevelopedPrefixParameters.settings.
Local Abbreviation start:=ArithmeticDevelopedFiringBudget.settings. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation pass:=ArithmeticLiftedPassStorage.fields. Local Abbreviation graph:=ArithmeticLiftedPassRows.edge.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Theorem at_application G X Z P w Q U D V T oh th p q addr x o ux br m t l y b A (small:bounded A)
 (route:=ArithmeticDevelopedOperandAncestry.below(ArithmeticDevelopedOperandAncestry.for_source X w(addr 2))x)(e:=config(start X Z w p addr)p(pass p)(addr 4)m)
 (authorized:derives G(grant X Z P w Q U D V T oh th))(child:derives G(root X Z P w addr x o ux br))
 (application:derives G(shape false x))(bank:derives G(models p))(paid:derives G(ready p q))
 (initial:bounds G p(addr 4)ux br)(final:bounds G p m t l)(prefix:derives G(path p(key(addr 4)ux br)(key m t l)))
 (firing:derives G(graph p m t l y b))(output:derives G(shape true y))
 (go:ArithmeticDevelopedPrefixedSelection.terminal_with true false(Some route)(w 7)G A X(wire e)):derives G A.
Proof.
 pose(occ:=and_left _ _ _ child);pose(pos:=and_right _ _ _ occ).
 pose(source:=and_right _ _ _ child);pose(signed:=and_left _ _ _ source);pose(ty:=and_left _ _ _ (and_right _ _ _ source)).
 assert(table:derives G(ArithmeticDevelopedSourceChecks.models X w))by get authorized.
 pose(inert0:=ArithmeticDevelopedInertPath.excludes G p q(Add(w 8)(ArithmeticFusedOccurrenceCopySpineDemand.carrier p))(addr 4)ux br m t l y b paid
  (ArithmeticDigitBounds.extend_left G(w 8)(ArithmeticFusedOccurrenceCopySpineDemand.carrier p))initial final
  (ArithmeticDevelopedOffsetPrefix.forget _ _ _ _ prefix)firing output).
 assert(visited:derives G(ArithmeticDevelopedOperandAncestry.visit route(addr 1)x(o 12))).
 { apply and_intro;[eapply ArithmeticFusedSelectedIndexedPath.pays;[exact pos|exact ty]|exact(and_left _ _ _ occ)]. }
 assert(enabled:derives G(ArithmeticDevelopedPrefixedSelection.guarded_node(Some route)(w 7)(wire e)x(o 12))).
 { apply and_intro.
   - unfold ArithmeticDevelopedPrefixedSelection.lexical;rewrite(subst_term_ext(w 7)_ Var(ArithmeticFusedSelectedQueryPolicy.own_variable e)),subst_term_identity;exact(and_left _ _ _ (and_right _ _ _ pos)).
   - change(derives G(ArithmeticDevelopedOperandAncestry.at_node route(wire e)x(o 12)));unfold ArithmeticDevelopedOperandAncestry.at_node.
     rewrite ArithmeticDevelopedOperandAncestry.own;apply and_intro;[exact visited|apply ArithmeticOrderDeductions.reflexive]. }
 exact(ArithmeticDevelopedPrefixedSelection.at_tracked G false(Some route)(w 7)(ArithmeticHereditaryNormalSetup.syntax_bound(obs X))(ArithmeticHereditaryNormalSetup.syntax_table(obs X))
  A small X e x(o 0)(o 12)ux br t l y b ltac:(get authorized)ltac:(get authorized)(and_right _ _ _ (and_right _ _ _ table))application signed
  (and_right _ _ _ (and_right _ _ _ pos))inert0 bank initial final prefix(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ paid)))firing(eq_reflexivity _ _)
  (ArithmeticDevelopedOperandAncestry.from_grant _ _ _ _ _ _ _ _ _ _ _ _ (addr 2)authorized)(and_left _ _ _ (and_right _ _ _ table))enabled go).
Qed.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node.
Local Abbreviation decl:=ArithmeticFusedOccurrenceCopySpineDeclaration.decl. Local Abbreviation sel:=ArithmeticFusedOccurrenceCopySpineTerminal.selected.
Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation obs0:=ArithmeticDevelopedPrefixDemand.observer.
Local Abbreviation pre:=ArithmeticDevelopedPrefixDemand.path. Local Abbreviation edge:=ArithmeticDevelopedSpineSweepDemand.edge.
Definition smaller_call G A X Z P w addr outer e:=forall J g z Y,mv G J g->(forall i,z i=rn g(e i))->Y=rx g X->forall f x T o uf ux bl br,
 node J Y z f x T o uf ux bl br->derives J(Le(Succ x)(rn g outer))->derives J(root Y(rn g Z)(rp g P)(rr g w)(rr g addr)x o ux br)->
 derives J(decl Y(z 1)(z 2)f(pi(o 0)(o 1)))->derives J(sel Y(z 1)(z 2)(box z)(z 3)(z 4)(z 5)f(pi(o 0)(o 1))uf bl)->
 forall K h F L,mv J K h->bounds K(obs0(rr h z))(rn h(z 31))(rn h(app uf ux))(rn h(tag(o 5)bl br))->
 bounds K(obs0(rr h z))(rn h(z 30))F L->derives K(pre(rr h z)(rn h(app uf ux))(rn h(tag(o 5)bl br))F L)->
 forall I v y b,mv K I v->derives I(edge(rr v(rr h z))(rn v F)(rn v L)y b)->derives I(rename_formula v(rename_formula h(rename_formula g A))).
Theorem at_smaller G X Z P w Q U D V T oh th p q addr x o ux br m t l y b A (small:bounded A)
 (route:=ArithmeticDevelopedOperandAncestry.below(ArithmeticDevelopedOperandAncestry.for_source X w(addr 2))x)(e:=config(start X Z w p addr)p(pass p)(addr 4)m)
 (authorized:derives G(grant X Z P w Q U D V T oh th))(child:derives G(root X Z P w addr x o ux br))
 (application:derives G(shape false x))(bank:derives G(models p))(paid:derives G(ready p q))
 (initial:bounds G p(addr 4)ux br)(final:bounds G p m t l)(prefix:derives G(path p(key(addr 4)ux br)(key m t l)))
 (firing:derives G(graph p m t l y b))(output:derives G(shape true y))
 (go:smaller_call G A X Z P w addr x(wire e)):derives G A.
Proof.
 eapply(at_application G X Z P w Q U D V T oh th p q addr x o ux br m t l y b A small authorized child application bank paid initial final prefix firing output).
 intros J h z Y more eq ey fn x1 C o1 uf1 ux1 bl1 br1 frame allow0 lookup picked;subst Y.
 pose(Y:=rx h X);pose(w1:=rr h w);pose(s1:=rr h addr).
 pose proof(and_right _ _ _ (and_right _ _ _ allow0))as reached0.
 change(derives J(ArithmeticDevelopedOperandAncestry.at_node route z(app fn x1)(ArithmeticFusedSelectedApplication.label o1)))in reached0.
 pose proof(ArithmeticDevelopedOperandAncestry.smaller J route z fn x1 _ reached0)as smaller.
 rewrite(ArithmeticDevelopedOperandAncestry.at_env route e h z eq)in smaller.
 refine(go J h z Y more eq eq_refl fn x1 C o1 uf1 ux1 bl1 br1 frame smaller _ lookup picked).
 pose proof(more _ authorized)as auth;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in auth.
 pose proof(more _ child)as registered;rewrite ArithmeticDevelopedFiringAfterOffsets.right_entry_ren in registered.
 pose(anchor0:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ registered))).
 pose proof(and_left _ _ _ reached0)as path0;rewrite(ArithmeticDevelopedOperandAncestry.at_env route e h z eq),(eq 2)in path0.
 pose proof(and_left _ _ _ (and_right _ _ _ allow0))as lexical;unfold ArithmeticDevelopedPrefixedSelection.lexical in lexical.
 assert(vars:forall k,ArithmeticFusedSelectedQueryPolicy.env z k=Var(h k)).
 {intro k;unfold ArithmeticFusedSelectedQueryPolicy.env;rewrite eq;change(rn h(ArithmeticFusedSelectedQueryPolicy.env(wire e)k)=Var(h k));rewrite ArithmeticFusedSelectedQueryPolicy.own_variable;reflexivity. }
 rewrite(subst_term_ext(w 7)_ _ vars),ArithmeticSubstitutionComposition.term_variables,(eq 22),(eq 23),(eq 1),(eq 3)in lexical.
 destruct frame as [orig func arg left0 right0 parent all0].
 rewrite(eq 1),(eq 2)in orig;rewrite(eq 0),(eq 1),(eq 2)in arg.
 unfold ArithmeticOccurrenceCopyDescent.move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,box in right0;
 cbn [Nat.add]in right0;rewrite(eq 3),(eq 4),(eq 5),(eq 6),(eq 7),(eq 8),(eq 9)in right0.
 exact(ArithmeticDevelopedOperandAncestry.right_operand J Y(rn h Z)(rp h P)w1(rn h Q)(rn h U)(rn h D)(rn h V)(rn h T)(rn h oh)(rn h th)
  (s1 0)(s1 1)(s1 2)(s1 3)(s1 4)(s1 5)fn x1 C o1 ux1 br1 auth anchor0 orig path0 lexical arg right0).
Qed.
End ArithmeticDevelopedOperandSpine.
Print Assumptions ArithmeticDevelopedOperandSpine.at_application.
Print Assumptions ArithmeticDevelopedOperandSpine.at_smaller.
