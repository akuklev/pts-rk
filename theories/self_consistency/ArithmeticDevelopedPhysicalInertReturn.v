(** Discharge every enclosing application for the variable-headed
    alternative. Only a terminal returning a lambda can supply the
    remaining answer when its actual contractum is normal and has
    dependent product type. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTreeCodes
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampWitness
 ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedSpineSyntax
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticOccurrenceCopyDescent ArithmeticUniformStampObservers ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors
 ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticDevelopedFirstFiring ArithmeticDevelopedKeptFiring ArithmeticDevelopedPathInvariant ArithmeticFusedOccurrenceCopySpineDemand
 ArithmeticDevelopedPrefixDemand ArithmeticDevelopedSpineSweepDemand ArithmeticDevelopedPhysicalSpineFold ArithmeticDevelopedPhysicalSpineReturn ArithmeticDevelopedSweptInert
 ArithmeticDevelopedTypedInert ArithmeticFormulaSubstitution ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPhysicalInertReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation motive:=ArithmeticDevelopedSweptInert.motive. Local Abbreviation cap:=ArithmeticDevelopedSweptInert.capacity. Local Abbreviation answer:=ArithmeticDevelopedSweptInert.answer.
Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env. Local Abbreviation wire:=ArithmeticFusedSelectedQueryPolicy.wire.
Local Abbreviation result:=ArithmeticDevelopedSpineSweepDemand.result. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation edge:=ArithmeticDevelopedSpineSweepDemand.edge. Local Abbreviation grid:=ArithmeticDevelopedSpineSweepDemand.grid.
Local Abbreviation bank:=ArithmeticUniformStampObservers.models. Local Abbreviation obs:=ArithmeticDevelopedPrefixDemand.observer. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation route:=ArithmeticDevelopedPrefixDemand.path. Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation copy:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation hd:=ArithmeticFusedSelectedSpineSyntax.app_head. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lambda:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation closed:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation terminal:=ArithmeticDevelopedPhysicalSpineReturn.terminal.

Lemma divides G A e M n D y b U V (mc:derives G(conditions M))(typed:derives G(ty M n D y(pi U V)))
 (normal:derives G(nf M n y))(wide:derives G(Le y(cap e)))(go:derives G(Imp(lambda true y)(subst_formula(env e)A))):derives G(answer A e(pair y b)).
Proof.
 eapply or_elim;[exact(classical G(lambda true y))|apply or_right;eapply imp_elim;[apply under;exact go|apply here]|apply or_left,ArithmeticDevelopedSweptInert.record].
 eapply ArithmeticDevelopedTypedInert.at_product;[apply under;exact mc|apply under;exact typed|apply under;exact normal|apply here|apply under;exact wide].
Qed.

Lemma propagate G A (small:bounded A) X e:ArithmeticDevelopedPhysicalSpineReturn.parent G(motive A small)X e.
Proof.
 intros J g z H ext coords model fn x T o uf ux bl br node is_app K h F L step src dst path N i y b next pass.
 intros W j s more et el fs ft xs xt left right V k bit v last fields out0 mark0 observations child sibling ih.
 rewrite !ArithmeticDevelopedPhysicalSpineFold.result_ren.
 assert(fit:derives N(Le y((rr i(rr h z))24)))by(exact(ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ _ Shift[_;_;_;y;b]3 pass))).
 eapply(ArithmeticDevelopedSweptInert.from_child V A(rr k(rr j(rr i(rr h z))))bit v(rn k(rn j y))(rn k(rn j b)));[exact(last _ (more _ fit))|exact out0|exact ih].
Qed.

Theorem at_first G A (small:bounded A) X e t T l u a F L y b
 (ck:derives G(conditions(ArithmeticSelectedStampWitness.obs X)))(chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))
 (machine:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))(app0:derives G(hd t))(typed:derives G(signed X(e 0)(e 1)(e 2)t T l))
 (cp:derives G(copy(box e)(e 3)(e 4)(e 5)t l u a))(mp:derives G(bank(obs(wire e))))(table:derives G(tables(grid(wire e))))
 (src:bounds G(obs(wire e))(e 31)u a)(dst:bounds G(obs(wire e))(e 30)F L)(path:derives G(route(wire e)u a F L))(pass:derives G(edge(wire e)F L y b))
 (hit:derives G(Not(closed(cap(wire e))y)))(base:terminal G(motive A small)X(wire e)):derives G A.
Proof.
 pose(all0:=ArithmeticDevelopedPhysicalSpineReturn.fold G(motive A small)X(wire e)t T l u a F L y b ck chart machine app0 typed cp mp table src dst path pass base(propagate G A small X(wire e))).
 eapply or_elim;[exact all0|apply false_elim;eapply imp_elim;[apply under;exact hit|apply(ArithmeticDevelopedSweptInert.recover _ (cap(wire e)) y b);apply here]|].
 pose(eq0:=ArithmeticFormulaSubstitution.subst_formula_ext A(env(wire e))Var(ArithmeticFusedSelectedQueryPolicy.own_variable e)).
 rewrite ArithmeticFormulaSubstitution.subst_formula_identity in eq0;exact(eq_rect _ (fun U=>derives(subst_formula(env(wire e))A::G)U)(here _ _) _ eq0).
Qed.
Theorem at_recorded G A (small:bounded A) X e t T l u a F L y b p q m v mark out c
 (ck:derives G(conditions(ArithmeticSelectedStampWitness.obs X)))(chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))
 (machine:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))(app0:derives G(hd t))(typed:derives G(signed X(e 0)(e 1)(e 2)t T l))
 (cp:derives G(copy(box e)(e 3)(e 4)(e 5)t l u a))(mp:derives G(bank(obs(wire e))))(table:derives G(tables(grid(wire e))))
 (src:bounds G(obs(wire e))(e 31)u a)(dst:bounds G(obs(wire e))(e 30)F L)(path:derives G(route(wire e)u a F L))(pass:derives G(edge(wire e)F L y b))
 (r:derives G(ArithmeticLiftedPassStorage.ready p q))(width:derives G(Le(ArithmeticFusedOccurrenceCopySpineDemand.carrier p)(e 21)))
 (final_bounds:bounds G p m v mark)(trace:ArithmeticDevelopedFirstFiring.recorded G p(e 30)F L y b m v mark out c)
 (last:derives G(ArithmeticLiftedPassRows.edge p m v mark out c))(lam:derives G(lambda true out))(base:terminal G(motive A small)X(wire e)):derives G A.
Proof.
 eapply(at_first G A small X e t T l u a F L y b ck chart machine app0 typed cp mp table src dst path pass);[|exact base].
 eapply(ArithmeticDevelopedKeptFiring.after_first G p q(cap(wire e))(e 30)F L y b m v mark out c r);[|exact final_bounds|exact trace|exact last|exact lam].
 eapply transitive;[exact width|eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]].
Qed.
End ArithmeticDevelopedPhysicalInertReturn.
Print Assumptions ArithmeticDevelopedPhysicalInertReturn.divides.
Print Assumptions ArithmeticDevelopedPhysicalInertReturn.at_recorded.
