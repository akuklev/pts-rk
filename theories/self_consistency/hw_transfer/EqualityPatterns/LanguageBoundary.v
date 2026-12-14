(** The visible finite diagrams include a singleton. Moving a negation
    outside the whole universal prefix changes the transfer problem. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories Hilbert SuperexponentialCut EAInterpretation RelationalInterpretation
 FullNATInterpretation HSetoidSemantics EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
 EANativeModelLaws EANativeTowerSemantics EANativeTower EANativeDivision EANativeCutSum
 EASumSemantics SumRelationalSemantics EAModelCompleteness.
From AppendixA Require FiniteModel.
From FiniteReflection Require Diagram.
From CutTransfer Require Transfer.
From EqualityPatterns Require FiniteTruth.
Unset Implicit Arguments.

Definition two := Not(All(All(Eq(Var 0)(Var 1)))).
Theorem singleton m : ~ Diagram.T.den 0 0 (full_nat_translation m two).
Proof.
 intros no;apply no;intros x _ y _;change (y=x);apply FiniteModel.ext.
 pose proof(FiniteModel.bound 0 x)as hx;pose proof(FiniteModel.bound 0 y)as hy.
 change (FiniteModel.val 0 x<1)in hx;change(FiniteModel.val 0 y<1)in hy;lia.
Qed.
Theorem empty_at_every_stage m b : ~inhabited(Transfer.closed_at(Transfer.classifier two m b)).
Proof. intros [t];exact(singleton m (@FiniteTruth.every_level two m b t 0)). Qed.
Print Assumptions empty_at_every_stage.

Section Arithmetic.
Variable classic:forall P:Prop, ~~P->P.
Variable M:ea_rel_structure.
Variable HM:er_model M.
Let A:=er_model_algebra M HM.
Lemma small_cut x (has:ent_superexp M x) : eas_domain M superexp_cut_template x.
Proof.
 apply(proj2(ent_superexp_denote M classic HM (fun _=>x) (Var 0) x (er_var_eval M A _ 0)));exact has.
Qed.
Lemma two_values (is_double:bool) :
 let dom:= if is_double then double_superexp_cut_template else superexp_cut_template in
 exists z o, eas_domain M dom z /\ eas_domain M dom o /\ ~er_equality M o z.
Proof.
 destruct(er_zero_total M A)as [z hz].
 destruct(er_unary_total M A 0 z)as [o ho].
 pose(B:=ean_model_base_laws M classic HM).
 pose proof(ent_bounded_tower_zero M classic HM z hz)as tower.
 assert (small:eas_domain M superexp_cut_template z) by (apply small_cut;now exists z).
 assert (different:~er_equality M o z) by exact(erb_successor_nonzero M B z o z ho hz).
 exists z,o;destruct is_double;cbn zeta;[|split;[exact small|split;[|exact different]]].
 - assert(sum:er_addition M z z z) by (apply(proj2(er_add_zero_iff M A B z z z hz));apply er_eq_refl,A).
   split;[|split;[|exact different]];apply(proj2(eanc_double_cut_denote M classic A _));exists z;split;auto.
   + now left.
   + right;exists z;auto.
 - destruct(er_unary_total M A 1 z)as [v hv];apply small_cut;exists v.
   exact(ent_bounded_tower_successor M classic HM z o z v ho hv tower).
Qed.
End Arithmetic.
Theorem ea_two (classic:forall P:Prop, ~~P->P) (is_double:bool) :
 Provable TEA ((if is_double then ea_double_superexp_translation else ea_superexp_translation)two).
Proof.
 apply(ea_model_semantic_completeness classic);[destruct is_double;reflexivity|destruct is_double;reflexivity|].
 intros M HM rho. set(dom:=if is_double then double_superexp_cut_template else superexp_cut_template).
 assert (domain:scoped 1 dom=true)by(destruct is_double;reflexivity).
 assert (goal:translate(ea_arithmetic_interpretation dom)two =
    (if is_double then ea_double_superexp_translation else ea_superexp_translation)two)
    by (destruct is_double;reflexivity).
 rewrite <-goal. apply(proj2(eas_interpretation_denote M (er_model_algebra M HM) dom two domain eq_refl rho)).
 destruct(two_values classic M HM is_double)as [z [o [hz [ho different]]]].
 intro all;exact(different(all z hz o ho)).
Qed.
Print Assumptions ea_two.
Theorem no_unrestricted_forward (classic:forall P:Prop, ~~P->P) (is_double:bool) :
 ~ (forall phi, formula_wf TPred phi=true -> closed phi=true ->
      Provable TEA ((if is_double then ea_double_superexp_translation else ea_superexp_translation)phi) ->
      exists m b, inhabited(Transfer.closed_at(Transfer.classifier phi m b))).
Proof.
 intro alleged;destruct(alleged two eq_refl eq_refl (ea_two classic is_double))as [m [b yes]].
 exact(empty_at_every_stage m b yes).
Qed.
Print Assumptions no_unrestricted_forward.
Example outside_prefix : pi1_pred_sentenceb two=false.
Proof. reflexivity. Qed.
Print Assumptions outside_prefix.
