(** Prepend an independent counted Standard prefix to the literal normal-order
    suffix produced by the forward induction. Keep the same digit word and
    length when translating its steps to the compatible beta relation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticNormalHistorySyntax ArithmeticNormalHistoryRows ArithmeticNormalStepProgram ArithmeticNormalOriginal ArithmeticOriginalStepProgram
 ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticBoundedBlockMapping ArithmeticPrefixRules ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticElementaryForwardSyntax ArithmeticElementaryForwardModels ArithmeticElementaryForward ArithmeticElementaryForwardBridge ArithmeticElementaryForwardSteps ArithmeticFixedForwardInvariant
 ArithmeticFixedForwardIteration ArithmeticFixedForwardModels ArithmeticForwardState ArithmeticModelTelescope ArithmeticStandardChainSyntax ArithmeticStandardProgram
 ArithmeticSeededStandardReadback ArithmeticSeededGreedyReadback ArithmeticGreedySeparateReadback ArithmeticConstructedStandardReadbackSyntax
 ArithmeticAdditionOrder ArithmeticFixedForwardSyntax ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticFusedReadSuffix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term.
Local Abbreviation ren f p:=(fun i=>rn f (p i)).
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation row:=ArithmeticNormalHistorySyntax.row.
Local Abbreviation rows:=ArithmeticNormalHistorySyntax.rows. Local Abbreviation prefix:=ArithmeticSeededGreedyReadback.start.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation original:=ArithmeticElementaryForwardSyntax.original.
Local Abbreviation steps:=ArithmeticElementaryForwardSyntax.steps. Local Abbreviation base:=ArithmeticElementaryForwardModels.base.
Local Abbreviation setup:=ArithmeticElementaryForwardSyntax.inputs. Local Abbreviation package:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain. Local Abbreviation cost:=ArithmeticGreedySeparateReadback.budget.

Lemma translate_row G B R m N V Q O n L i
 (mn:derives G(ArithmeticNormalizedFacts.model B R m N(Succ B)))
 (mq:derives G(ArithmeticNormalStepProgram.model V N(Succ B)Q))(mo:derives G(ArithmeticOriginalStepProgram.model V R m O))
 (r:derives G(row V Q n L i)):derives G(row V O n L i).
Proof.
 unfold row in *;eapply ArithmeticBoundedBlockMapping.map_block;[|exact r].
 match goal with |-derives (?A::?C) _=>pose(p:=here C A);pose(f:=fun i=>2+i);pose(move:=ArithmeticSourceModelWitnesses.under_block 2 G V A)end.
 apply and_intro;[exact(and_left _ _ _ p)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ p))|]].
 eapply(ArithmeticNormalOriginal.same_carrier _ (up 2 B)(up 2 R)(up 2 m)(up 2 N)(up 2 V)(up 2 Q)(up 2 O)(up 2 n)(Var 1)(Var 0));
 [lift move mn ArithmeticNormalizedFacts.model_rename|lift move mq ArithmeticNormalStepProgram.model_rename|lift move mo ArithmeticOriginalStepProgram.model_rename|exact(and_right _ _ _ (and_right _ _ _ p))].
Qed.

Lemma translate G B R m N V Q O n t z l L
 (mn:derives G(ArithmeticNormalizedFacts.model B R m N(Succ B)))
 (mq:derives G(ArithmeticNormalStepProgram.model V N(Succ B)Q))(mo:derives G(ArithmeticOriginalStepProgram.model V R m O))
 (walk:derives G(hist V Q n t z l L)):derives G(hist V O n t z l L).
Proof.
 unfold hist;apply and_intro;[field walk|apply and_intro;[field walk|apply and_intro;[field walk|apply and_intro;[field walk|]]]].
 unfold rows,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro.
 match goal with |-derives (?A::?B0::?C) _=>assert(move:mv G(A::B0::C) S)by(intros F h;apply under,under,renaming;exact h)end.
 eapply(translate_row _ (shift_term B)(shift_term R)(shift_term m)(shift_term N)(shift_term V)(shift_term Q)(shift_term O)(shift_term n)(shift_term L)(Var 0));
 [lift move mn ArithmeticNormalizedFacts.model_rename|lift move mq ArithmeticNormalStepProgram.model_rename|lift move mo ArithmeticOriginalStepProgram.model_rename|].
 eapply ArithmeticNormalHistoryRows.use_rows;[lift move (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ walk) ArithmeticNormalHistorySyntax.rows_rename|apply here].
Qed.

Definition bill f I s j:=cost(original f)(steps f)I(original f)(steps f)(f 5)s(Add j(f 7)).
Lemma bill_ren f I s j g:rn g(bill f I s j)=bill(ren g f)(rn g I)(rn g s)(rn g j).
Proof. unfold bill;rewrite ArithmeticGreedySeparateReadback.budget_rename,ArithmeticElementaryForwardSyntax.original_rename,ArithmeticElementaryForwardSyntax.steps_rename;reflexivity. Qed.

Lemma assembled G f g (p:nat->term) s j O (b:derives G(base f g))
 (mq:derives G(ArithmeticNormalStepProgram.model(steps f)(g 5)(Succ(steps f))(g 13)))
 (mo:derives G(ArithmeticOriginalStepProgram.model(steps f)(g 4)(Succ(original f))O))
 (in0:derives G(setup f))(start:derives G(prefix p(f 5)s j(f 10))):
 derives G(package(bill f(p 0)s j)(f 5)s(f 8)).
Proof.
 pose(init:=ArithmeticElementaryForwardBridge.initialize G f g b mq in0).
 pose(cfg:=ArithmeticElementaryForwardModels.forward_conditions G f g b mq).
 pose(h:=ArithmeticFixedForwardIteration.run G (ArithmeticElementaryForwardSyntax.forward f g)(f 7)(f 6)(f 10)Zero(f 9)cfg init).
 pose(fwd:=ArithmeticFixedForwardInvariant.forward G _ _ _ _ _ _ init).
 pose(norm:=ArithmeticElementaryForwardModels.normal_target G f g b mq (ArithmeticForwardState.normal_target G _ _ _ _ _ _ _ _ _ _ _ fwd)).
 pose(charts:=and_left _ _ _ (and_right _ _ _ b)).
 assert(mr:derives G(model(original f)(g 4)(Succ(original f))))by exact(ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ charts).
 assert(mn:derives G(ArithmeticNormalizedFacts.model(steps f)(g 4)(Succ(original f))(g 5)(Succ(steps f))))by exact(ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ charts).
 clearbody h;change(derives G(ArithmeticNormalHistorySyntax.result(steps f)(g 13)(f 5)(f 10)(f 8)(f 7))) in h.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 _);[|exact h];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,bill_ren.
 match goal with |-derives (?A::?C) _=>pose(move:=ArithmeticSourceModelWitnesses.under_block 2 G(ArithmeticNormalHistorySyntax.storage(steps f)) A);pose(pt:=here C A)end.
 pose(k:=fun i=>2+i). pose(v:=ren k f). pose(z:=ren k p).
 pose proof(move _ start)as st;rewrite ArithmeticSeededGreedyReadback.start_ren in st.
 pose proof(move _ mn)as mn1;rewrite ArithmeticNormalizedFacts.model_rename in mn1.
 pose proof(move _ mq)as mq1;rewrite ArithmeticNormalStepProgram.model_rename in mq1.
 pose proof(move _ mo)as mo1;rewrite ArithmeticOriginalStepProgram.model_rename in mo1.
 pose(walk:=translate _ _ _ _ _ _ _ _ _ _ _ _ _ mn1 mq1 mo1 (and_right _ _ _ pt)).
 match goal with |-derives ?C _=> change(derives C (package(bill v(z 0)(up 2 s)(up 2 j))(v 5)(up 2 s)(v 8)))end.
 unfold bill;fold v;replace (original v) with (up 2(original f)) by apply ArithmeticElementaryForwardSyntax.original_rename;replace (steps v) with (up 2(steps f)) by apply ArithmeticElementaryForwardSyntax.steps_rename.
 eapply(ArithmeticSeededStandardReadback.read _ (up 2(original f))(up 2(steps f))(z 0)(up 2(original f))(up 2(steps f))(z 1)(z 2)(z 3)
   (up 2(g 4))(up 2 O)(z 4)(z 5)(z 6)(z 7)(up 2(g 4))(up 2(g 5))(v 5)(up 2 s)(up 2 j)(v 10)(v 8)(Var 1)(Var 0)).
 - apply ArithmeticGreedySeparateReadback.monotone,ArithmeticAdditionOrder.monotone;[apply reflexive|exact(and_left _ _ _ pt)].
 - lift move mr model_rename. - exact mo1. - field st. - field st. - field st.
 - lift move mr model_rename. - exact mn1. - exact walk. - lift move norm ArithmeticNormalizedFacts.fact_rename.
Qed.

Local Opaque ArithmeticElementaryForwardSyntax.steps ArithmeticElementaryForwardSyntax.original.
Lemma shift_original f R O:
 ArithmeticOriginalStepProgram.model(shift_term(steps f))R(shift_term(Succ(original f)))O=ArithmeticOriginalStepProgram.model(steps(ren S f))R(Succ(original(ren S f)))O.
Proof. unfold shift_term;change(rn S (Succ(original f))) with (Succ(rn S(original f)));rewrite ArithmeticElementaryForwardSyntax.steps_rename,ArithmeticElementaryForwardSyntax.original_rename;reflexivity. Qed.

Lemma with_original G f g p s j (b:derives G(base f g))
 (mq:derives G(ArithmeticNormalStepProgram.model(steps f)(g 5)(Succ(steps f))(g 13)))
 (in0:derives G(setup f))(start:derives G(prefix p(f 5)s j(f 10))):derives G(package(bill f(p 0)s j)(f 5)s(f 8)).
Proof.
 eapply ex_elim;[exact(ArithmeticOriginalStepProgram.exists_model G(steps f)(g 4)(Succ(original f)))|].
 unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,bill_ren.
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(mo:=and_right _ _ _ (here C A))end.
 eapply(assembled _ (ren S f)(ren S g)(ren S p)(shift_term s)(shift_term j)(Var 0));
 [lift m b ArithmeticElementaryForwardModels.base_rename| | |lift m in0 ArithmeticElementaryForwardSyntax.inputs_rename|lift m start ArithmeticSeededGreedyReadback.start_ren].
 - pose proof(m _ mq)as x;rewrite ArithmeticNormalStepProgram.model_rename in x;cbn[rename_term]in x;rewrite ArithmeticElementaryForwardSyntax.steps_rename in x;exact x.
 - exact(eq_rect _ (derives _) mo _ (shift_original f(shift_term(g 4))(Var 0))).
Qed.

Lemma with_base G f g p s j (b:derives G(base f g))(in0:derives G(setup f))(start:derives G(prefix p(f 5)s j(f 10))):
 derives G(package(bill f(p 0)s j)(f 5)s(f 8)).
Proof.
 eapply ex_elim;[exact(ArithmeticNormalStepProgram.exists_model G(steps f)(g 5)(Succ(steps f)))|].
 unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,bill_ren.
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(mq:=and_right _ _ _ (here C A))end.
 eapply(with_original _ (ren S f)(fun i=>match i with 13=>Var 0|_=>shift_term(g i)end)(ren S p)(shift_term s)(shift_term j));
 [lift m b ArithmeticElementaryForwardModels.base_rename| |lift m in0 ArithmeticElementaryForwardSyntax.inputs_rename|lift m start ArithmeticSeededGreedyReadback.start_ren].
 exact(eq_rect _ (derives _) mq _ (ArithmeticElementaryForwardSteps.forward_step_shift f(shift_term(g 5))(Var 0))).
Qed.

Theorem append G f p s j (in0:derives G(setup f))(start:derives G(prefix p(f 5)s j(f 10))):
 derives G(package(bill f(p 0)s j)(f 5)s(f 8)).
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
 unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,bill_ren.
 exact(with_base _ (ren k f)(fun z=>Var(12-z))(ren k p)(up 13 s)(up 13 j)charts ltac:(lift m in0 ArithmeticElementaryForwardSyntax.inputs_rename)ltac:(lift m start ArithmeticSeededGreedyReadback.start_ren)).
Qed.

End ArithmeticFusedReadSuffix.
Print Assumptions ArithmeticFusedReadSuffix.translate.
Print Assumptions ArithmeticFusedReadSuffix.append.
Print Assumptions ArithmeticFusedReadSuffix.assembled.
