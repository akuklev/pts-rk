(** A raw variable-headed spine has no weak-head successor, even when
    some of its arguments have no readback in the observing checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticFusedOccurrenceCopyVariableSpine ArithmeticFusedOccurrenceCopySpineClosed ArithmeticNormalizedInversion ArithmeticCapturedWeakApplication
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticAuxiliaryTypingConstructors
 ArithmeticFormulaActions ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticSourceModelWitnesses ArithmeticClauseRenaming ArithmeticDigitSubstitution.
Module ArithmeticFusedVariableSpineWeak.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation weak Q n t d u:=(ArithmeticNormalizedFacts.fact(normal_table Q)(Succ(normal_bound Q))ArithmeticNormalizedProgram.WeakTarget[n;t;d;u]).
Local Abbreviation row:=ArithmeticFusedOccurrenceCopyVariableSpine.row. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyVariableSpine.model.
Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Definition point D Z Q t n d u:=Imp(row D Z t)(Not(weak Q n t d u)).
Definition line D Z Q t:=ArithmeticBoundedQuantifierBlocks.alls 3(normal_bound Q)(point(up 3 D)(up 3 Z)(up_parameters 3 Q)(up 3 t)(Var 0)(Var 1)(Var 2)).
Definition property D Z Q:=line(shift_term D)(shift_term Z)(rename_parameters S Q)(Var 0).
Lemma point_sub D Z Q t n d u f:subst_formula f(point D Z Q t n d u)=
 point(st f D)(st f Z)(subst_parameters f Q)(st f t)(st f n)(st f d)(st f u).
Proof. unfold point,Not;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_sub;unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma point_ren D Z Q t n d u f:rename_formula f(point D Z Q t n d u)=
 point(rn f D)(rn f Z)(rename_parameters f Q)(rn f t)(rn f n)(rn f d)(rn f u).
Proof. unfold point,Not;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma line_sub D Z Q t f:subst_formula f(line D Z Q t)=line(st f D)(st f Z)(subst_parameters f Q)(st f t).
Proof. unfold line;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma line_ren D Z Q t f:rename_formula f(line D Z Q t)=line(rn f D)(rn f Z)(rename_parameters f Q)(rn f t).
Proof. unfold line;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma prop_inst D Z Q t:inst t(property D Z Q)=line D Z Q t.
Proof. unfold property,inst;rewrite line_sub,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren D Z Q f:rename_formula(lift_rename f)(property D Z Q)=property(rn f D)(rn f Z)(rename_parameters f Q).
Proof. unfold property;rewrite line_ren,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma prior_ren D Z Q t f:rename_formula f(before(property D Z Q)t)=before(property(rn f D)(rn f Z)(rename_parameters f Q))(rn f t).
Proof. rewrite before_rename,prop_ren;reflexivity. Qed.
Lemma line_bounded D Z Q t:bounded(line D Z Q t).
Proof. apply alls_bounded,bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_imp;[apply ArithmeticNormalizedFacts.fact_bounded|constructor]]. Qed.

Lemma use G D Z Q t n d u (l:derives G(line D Z Q t))(r:derives G(row D Z t))(w:derives G(weak Q n t d u)):derives G Bot.
Proof.
 pose(s:=fun j=>nth j[n;d;u]Zero).
 pose(b:=fun j=>ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.WeakTarget[n;t;d;u]j w).
 assert(fit:forall i,i<3->derives G(Le(s i)(normal_bound Q)))by(intros [|[|[|i]]] lt0;first[exact(b 0)|exact(b 2)|exact(b 3)|lia]).
 pose proof(ArithmeticUniversalBlocks.assigned 3 G(normal_bound Q)_ s fit l)as h;rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in h.
 exact(imp_elim _ _ _ (imp_elim _ _ _ h r)w).
Qed.

Lemma exclude G D Z Q t n d u (mz:derives G(model D Z))(mq:derives G(conditions Q))(prev:derives G(before(property D Z Q)t))
 (r:derives G(row D Z t))(w:derives G(weak Q n t d u)):derives G Bot.
Proof.
 eapply(ArithmeticFusedOccurrenceCopyVariableSpine.open_row G D Z t Bot mz r).
 - intros J f x m eq.
   pose proof(m _ w)as w1;rewrite ArithmeticNormalizedFacts.fact_rename in w1.
   eapply(ArithmeticNormalizedInversion.weak_invert J TVar _ _ _ _ _ (rn f n)x(rn f d)(rn f u));[
     exact(normal_model _ _ ltac:(lift m mq conditions_rename))|].
   eapply ArithmeticFactTransport.transport;[|exact w1];repeat first[split|apply eq_reflexivity|apply symmetry;exact eq|exact tt].
 - intros J f a b m eq child. pose(K0:=rename_parameters f Q). pose(mm:=ltac:(lift m mq conditions_rename):derives J(conditions K0)).
   pose proof(m _ w)as w1;rewrite ArithmeticNormalizedFacts.fact_rename in w1.
   assert(edge:derives J(weak K0(rn f n)(app a b)(rn f d)(rn f u)))by(eapply ArithmeticFactTransport.transport;[|exact w1];repeat first[split|apply eq_reflexivity|apply symmetry;exact eq|exact tt]).
   pose(sm:=right_equality _ _ _ _ eq(ArithmeticBinaryConstructors.first_bound J TApp a b)).
   pose(past:=ltac:(lift m prev prior_ren):derives J(before(property(rn f D)(rn f Z)K0)(rn f t))).
   pose proof(ArithmeticPrefixRules.use_row J _ _ _ past sm)as ih;rewrite prop_inst in ih.
   eapply(ArithmeticCapturedWeakApplication.project J K0(rn f n)a b(rn f d)(rn f u)Bot mm edge).
   + intros K g A B j k more ef _ _. eapply ArithmeticFusedOccurrenceCopySpineClosed.no_lambda_row.
     * assert(tab:derives J(model(rn f D)(rn f Z)))by(lift m mz ArithmeticFusedOccurrenceCopyVariableSpine.model_ren). pose proof(more _ tab)as h;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in h;exact h.
     * eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[exact ef|lift more child ArithmeticFusedOccurrenceCopyVariableSpine.row_ren].
   + intros K g j v more _ _ step.
     exact(use K(rn g(rn f D))(rn g(rn f Z))(rename_parameters g K0)(rn g a)(rn g(rn f n))j v
       ltac:(lift more ih line_ren)ltac:(lift more child ArithmeticFusedOccurrenceCopyVariableSpine.row_ren)step).
Qed.

Lemma at_table G D Z Q t n d u (mz:derives G(model D Z))(mq:derives G(conditions Q))(r:derives G(row D Z t))(w:derives G(weak Q n t d u)):derives G Bot.
Proof.
 assert(all0:derives G(All(property D Z Q))).
 { apply ArithmeticStrongInduction.course_of_values;[apply line_bounded|].
   apply all_intro,imp_intro. match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(prev:=here C A);pose(J:=A::C)end.
   assert(previous:derives J(before(property(shift_term D)(shift_term Z)(rename_parameters S Q))(Var 0))).
   { change(derives J(before(property(rn S D)(rn S Z)(rename_parameters S Q))(Var 0)));rewrite <-prop_ren;exact prev. }
   unfold property at 1;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
   pose(Q0:=rename_parameters S Q). pose(f:=fun j=>3+j).
   match goal with |-derives (?W::?H::?C) _=>pose(J1:=W::H::C);pose(more:=fun X (x:derives J X)=>under _ W _ (under _ H _ (push 3(normal_bound Q0)J X x)));pose(edge:=here(H::C)W);pose(cell:=under _ W _ (here C H))end.
   eapply(exclude J1(up 3(shift_term D))(up 3(shift_term Z))(up_parameters 3 Q0)(up 3(Var 0))(Var 0)(Var 1)(Var 2));[| | |exact cell|exact edge].
   - pose proof(m _ mz)as h;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in h;pose proof(more _ h)as z;unfold raise in z;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in z;exact z.
   - pose proof(m _ mq)as h;rewrite conditions_rename in h;pose proof(more _ h)as z;unfold raise in z;rewrite conditions_rename in z;exact z.
   - pose proof(more _ previous)as z;unfold raise in z;rewrite prior_ren in z;exact z. }
 pose proof(all_elim _ _ t all0)as l;rewrite prop_inst in l;exact(use _ _ _ _ _ _ _ _ l r w).
Qed.

Theorem no_weak G Q D n t d u (mq:derives G(conditions Q))(inert:derives G(ArithmeticFusedOccurrenceCopySpineClosed.inert D t))
 (step:derives G(weak Q n t d u)):derives G Bot.
Proof.
 eapply(ArithmeticFusedOccurrenceCopySpineClosed.fresh G D Bot);intros J f Z m b tab.
 eapply(at_table J(rn f D)Z(rename_parameters f Q)(rn f t)(rn f n)(rn f d)(rn f u)tab ltac:(lift m mq conditions_rename)).
 - eapply ArithmeticFusedOccurrenceCopySpineClosed.at_table;[exact b|exact tab|lift m inert ArithmeticFusedOccurrenceCopySpineClosed.inert_ren].
 - lift m step ArithmeticNormalizedFacts.fact_rename.
Qed.
End ArithmeticFusedVariableSpineWeak.
Print Assumptions ArithmeticFusedVariableSpineWeak.no_weak.
