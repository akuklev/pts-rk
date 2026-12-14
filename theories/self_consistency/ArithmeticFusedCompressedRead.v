(** Count the source of a Standard prefix followed by the physical forward
    suffix. Only digit sizes and the two paid lengths enter the count. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOriginalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticNormalStepProgram ArithmeticFixedForwardSyntax ArithmeticFixedForwardBudget ArithmeticFixedForwardInvariant ArithmeticFixedForwardIteration
 ArithmeticElementaryForwardSyntax ArithmeticElementaryForwardModels ArithmeticElementaryForwardSteps ArithmeticElementaryForward ArithmeticElementaryForwardBridge
 ArithmeticForwardState ArithmeticFusedCountedObserver ArithmeticFusedCountedSuffix ArithmeticFusedSuffixCompression ArithmeticGreedySeparateReadback
 ArithmeticGreedyStandardCount ArithmeticGreedyWalkCombine ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticSeededGreedyReadback
 ArithmeticNormalHistorySyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStandardChainSyntax ArithmeticModelTelescope.
Module ArithmeticFusedCompressedRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation packet:=ArithmeticFusedCountedObserver.packet. Local Abbreviation budget:=ArithmeticGreedySeparateReadback.budget.
Local Abbreviation cap:=ArithmeticGreedyStandardCount.count. Local Abbreviation compact:=ArithmeticFusedSuffixCompression.carrier.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation prefix:=ArithmeticSeededGreedyReadback.start. Local Abbreviation original:=ArithmeticElementaryForwardSyntax.original.
Local Abbreviation steps:=ArithmeticElementaryForwardSyntax.steps. Local Abbreviation seed:=ArithmeticElementaryForwardSyntax.seed.
Local Abbreviation base:=ArithmeticElementaryForwardModels.base. Local Abbreviation setup:=ArithmeticElementaryForwardSyntax.inputs.
Local Abbreviation entry:=ArithmeticFixedForwardSyntax.entry. Local Abbreviation cfg:=ArithmeticFixedForwardSyntax.conditions.
Local Abbreviation walk:=ArithmeticNormalHistorySyntax.result. Local Abbreviation om:=ArithmeticOriginalStepProgram.model.
Local Abbreviation step:=ArithmeticFixedForwardBudget.step. Local Abbreviation src:=ArithmeticFixedForwardBudget.original.
Definition width f:=compact(seed f)(f 7).
Definition price f j:=cap(width f)(Add j(f 7)).
Definition chart f I s j:=budget(original f)(width f)I(original f)(steps f)(f 5)s(Add j(f 7)).
Definition result f I s j:=packet(chart f I s j)(f 5)s(price f j)(f 8).
Lemma width_ren f g:rn g(width f)=width(ren g f).
Proof. unfold width;rewrite ArithmeticFusedSuffixCompression.carrier_ren,ArithmeticElementaryForwardSyntax.seed_rename;reflexivity. Qed.
Lemma result_ren f I s j g:rename_formula g(result f I s j)=result(ren g f)(rn g I)(rn g s)(rn g j).
Proof. unfold result,chart,price;rewrite ArithmeticFusedCountedObserver.packet_ren,ArithmeticGreedySeparateReadback.budget_rename,ArithmeticFusedCountedSuffix.count_ren,width_ren,ArithmeticElementaryForwardSyntax.original_rename,ArithmeticElementaryForwardSyntax.steps_rename;reflexivity. Qed.

Local Opaque step src compact.
Lemma compressed G f t z i O (V:=step(f 0)(f 1)(f 2))(U:=compact(f 0)(f 1))
 (cf:derives G(cfg f))(st:derives G(entry f Zero t))(len:derives G(Le i(f 1)))
 (w:derives G(walk V(f 11)(f 13)t z i))(mo:derives G(om U(f 7)(Succ(src(f 0)(f 1)(f 2)))O)):
 derives G(walk U O(f 13)t z i).
Proof.
 unfold walk in w;eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 _);[|exact w];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticNormalHistorySyntax.result_rename.
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(ArithmeticNormalHistorySyntax.storage V) A);pose(pt:=here C A);pose(J:=A::C)end.
 pose(k:=fun a=>2+a). pose(q:=ren k f).
 eapply ArithmeticGreedyWalkCombine.enlarge;[exact(and_left _ _ _ pt)|].
 unfold U;rewrite ArithmeticFusedSuffixCompression.carrier_ren.
 eapply(ArithmeticFusedSuffixCompression.compress _ q(up 2 t)(up 2 z)(Var 1)(Var 0)(up 2 O));
 [lift m cf ArithmeticFixedForwardSyntax.conditions_rename|lift m st ArithmeticFixedForwardSyntax.entry_rename|eapply transitive;[exact(and_left _ _ _ pt)|exact(m _ len)]| |].
 - pose proof(and_right _ _ _ pt)as wh;change(derives J (ArithmeticNormalHistorySyntax.history(rn k V)(up 2(f 11))(up 2(f 13))(up 2 t)(up 2 z)(Var 1)(Var 0)))in wh;unfold V in wh;rewrite ArithmeticFixedForwardBudget.step_rename in wh;exact wh.
 - pose proof(m _ mo)as mm;rewrite ArithmeticOriginalStepProgram.model_rename in mm;cbn[rename_term]in mm;unfold U in mm;
   rewrite ArithmeticFusedSuffixCompression.carrier_ren,ArithmeticFixedForwardBudget.original_rename in mm;exact mm.
Qed.

Local Opaque seed.
Lemma assembled G f g (p:nat->term) s j O (b:derives G(base f g))
 (mq:derives G(ArithmeticNormalStepProgram.model(steps f)(g 5)(Succ(steps f))(g 13)))
 (mo:derives G(om(width f)(g 4)(Succ(original f))O))
 (in0:derives G(setup f))(start:derives G(prefix p(f 5)s j(f 10))):derives G(result f(p 0)s j).
Proof.
 pose(v:=ArithmeticElementaryForwardSyntax.forward f g).
 pose(init:=ArithmeticElementaryForwardBridge.initialize G f g b mq in0).
 pose(conf:=ArithmeticElementaryForwardModels.forward_conditions G f g b mq).
 pose(h:=ArithmeticFixedForwardIteration.run G v(f 7)(f 6)(f 10)Zero(f 9)conf init).
 pose(st:=ArithmeticFixedForwardInvariant.target_entry G v _ _ _ _ _ init).
 pose(small:=compressed G v(f 10)(f 8)(f 7)O conf st(reflexive _ _)h mo).
 pose(fwd:=ArithmeticFixedForwardInvariant.forward G v _ _ _ _ _ init).
 pose(norm:=ArithmeticElementaryForwardModels.normal_target G f g b mq (ArithmeticForwardState.normal_target G _ _ _ _ _ _ _ _ _ _ _ fwd)).
 pose(charts:=and_left _ _ _ (and_right _ _ _ b)).
 assert(mr:derives G(model(original f)(g 4)(Succ(original f))))by exact(ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ charts).
 assert(mn:derives G(ArithmeticNormalizedFacts.model(steps f)(g 4)(Succ(original f))(g 5)(Succ(steps f))))by exact(ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ charts).
 clearbody small;change(derives G(walk(width f)O(f 5)(f 10)(f 8)(f 7)))in small.
 unfold result;apply ArithmeticFusedCountedObserver.build;intros K k R N H S X move cm ox.
 unfold price;rewrite ArithmeticFusedCountedSuffix.count_ren.
 eapply(ArithmeticFusedCountedSuffix.from_walk K (rn k(original f))(rn k(width f))(ren k p)(rn k(original f))(rn k(steps f))
  (rn k(g 4))(rn k O)(rn k(g 4))(rn k(g 5))(rn k(f 5))(rn k s)(rn k j)(rn k(f 10))(rn k(f 8))(rn k(f 7))(rn k(chart f(p 0)s j))R N H S X).
 - unfold chart;rewrite ArithmeticGreedySeparateReadback.budget_rename;apply reflexive.
 - lift move mr model_rename. - lift move mo ArithmeticOriginalStepProgram.model_rename. - lift move start ArithmeticSeededGreedyReadback.start_ren.
 - lift move mr model_rename. - lift move mn ArithmeticNormalizedFacts.model_rename. - lift move small ArithmeticNormalHistorySyntax.result_rename.
 - lift move norm ArithmeticNormalizedFacts.fact_rename. - exact cm. - exact ox.
Qed.
Lemma shift_original f R O:
 ArithmeticOriginalStepProgram.model(shift_term(width f))R(shift_term(Succ(original f)))O=ArithmeticOriginalStepProgram.model(width(ren S f))R(Succ(original(ren S f)))O.
Proof. unfold shift_term;change(rn S (Succ(original f))) with (Succ(rn S(original f)));rewrite width_ren,ArithmeticElementaryForwardSyntax.original_rename;reflexivity. Qed.

Lemma with_original G f g p s j (b:derives G(base f g))
 (mq:derives G(ArithmeticNormalStepProgram.model(steps f)(g 5)(Succ(steps f))(g 13)))
 (in0:derives G(setup f))(start:derives G(prefix p(f 5)s j(f 10))):derives G(result f(p 0)s j).
Proof.
 eapply ex_elim;[exact(ArithmeticOriginalStepProgram.exists_model G(width f)(g 4)(Succ(original f)))|].
 unfold shift_formula;rewrite result_ren.
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(mo:=and_right _ _ _ (here C A))end.
 eapply(assembled _ (ren S f)(ren S g)(ren S p)(shift_term s)(shift_term j)(Var 0));
 [lift m b ArithmeticElementaryForwardModels.base_rename| | |lift m in0 ArithmeticElementaryForwardSyntax.inputs_rename|lift m start ArithmeticSeededGreedyReadback.start_ren].
 - pose proof(m _ mq)as x;rewrite ArithmeticNormalStepProgram.model_rename in x;cbn[rename_term]in x;rewrite ArithmeticElementaryForwardSyntax.steps_rename in x;exact x.
 - exact(eq_rect _ (derives _) mo _ (shift_original f(shift_term(g 4))(Var 0))).
Qed.

Lemma with_base G f g p s j (b:derives G(base f g))(in0:derives G(setup f))(start:derives G(prefix p(f 5)s j(f 10))):
 derives G(result f(p 0)s j).
Proof.
 eapply ex_elim;[exact(ArithmeticNormalStepProgram.exists_model G(steps f)(g 5)(Succ(steps f)))|].
 unfold shift_formula;rewrite result_ren.
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(mq:=and_right _ _ _ (here C A))end.
 eapply(with_original _ (ren S f)(fun i=>match i with 13=>Var 0|_=>shift_term(g i)end)(ren S p)(shift_term s)(shift_term j));
 [lift m b ArithmeticElementaryForwardModels.base_rename| |lift m in0 ArithmeticElementaryForwardSyntax.inputs_rename|lift m start ArithmeticSeededGreedyReadback.start_ren].
 exact(eq_rect _ (derives _) mq _ (ArithmeticElementaryForwardSteps.forward_step_shift f(shift_term(g 5))(Var 0))).
Qed.

Theorem append G f p s j (in0:derives G(setup f))(start:derives G(prefix p(f 5)s j(f 10))):
 derives G(result f(p 0)s j).
Proof.
 pose(qs:=ArithmeticElementaryForward.requests(ArithmeticElementaryForwardSyntax.main f)(original f)(steps f)(ArithmeticElementaryForwardSyntax.counts f)(ArithmeticElementaryForwardSyntax.history_carrier f)).
 eapply(ArithmeticModelTelescope.use_certificates G qs).
 pose(k:=fun i=>13+i).
 match goal with |-derives (?A::?C) _=>assert(m:mv G(A::C)k)by(intros F h;apply under;exact(ArithmeticModelTelescope.push qs G F h));
 pose proof(eq_rect _ (fun F=>derives(A::C) F)(here C A)_ (ArithmeticElementaryForward.certificates_ready _ _ _ _ _))as cert end.
 match goal with |-derives ?C _=>assert(charts:derives C(ArithmeticElementaryForward.raised_base f))end.
 { unfold ArithmeticElementaryForward.raised_base,ArithmeticStandardChainSyntax.common,ArithmeticStandardChainSyntax.chain.
   repeat first[solve[let rec take h:=first[exact(and_right _ _ _ (and_left _ _ _ h))|let t:=constr:(and_right _ _ _ h)in take t]in take cert]|apply and_intro]. }
 rewrite ArithmeticElementaryForward.raised_base_ready in charts.
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_ren.
 exact(with_base _ (ren k f)(fun z=>Var(12-z))(ren k p)(up 13 s)(up 13 j)charts ltac:(lift m in0 ArithmeticElementaryForwardSyntax.inputs_rename)ltac:(lift m start ArithmeticSeededGreedyReadback.start_ren)).
Qed.

End ArithmeticFusedCompressedRead.
Print Assumptions ArithmeticFusedCompressedRead.append.
