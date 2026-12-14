(** The base branch of the literal full-NAT addition graph. The constructive
    stage witness below crosses a genuine gap at stage zero. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Hw Require Import Theories Syntax HInterpretation HFiniteMarginSemantics
 RelationalInterpretation FullNATInterpretation.
From Robinson Require Import FiniteFold.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix Transfer.
From Pi1Limits Require ForwardTable ForwardPrefix.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Definition both {n} (p q:FirstOrder.formula n) := neg (implication p (neg q)).
Lemma pair {n} G (p q:FirstOrder.formula n) (l:derives G p) (r:derives G q) :
 derives G (both p q).
Proof.
 apply implication_intro. eapply implication_elim;
 [eapply implication_elim;[apply here_rule|apply under,l]|apply under,r].
Qed.
Lemma left {n} G (p q:FirstOrder.formula n) (b:derives G (both p q)) : derives G p.
Proof.
 apply classical,implication_intro. eapply implication_elim;[apply under,b|].
 apply implication_intro,implication_intro. eapply implication_elim;
 [apply under,under,here_rule|apply under,here_rule].
Qed.
Lemma right {n} G (p q:FirstOrder.formula n) (b:derives G (both p q)) : derives G q.
Proof.
 apply classical,implication_intro. eapply implication_elim;[apply under,b|].
 apply implication_intro,under,here_rule.
Qed.

Definition natrow i := instantiate1 h_nat_template (Var i).
Definition sumrow x y z := Rel3 0 (Var x) (Var y) (Var z).
Definition iszero y := Rel1 0 (Var y).

Section Row.
Context {k:nat} (G:list(FirstOrder.formula k)) (top c data env:FirstOrder.term k).
Local Abbreviation r := (Reading.read top c data env).
Local Abbreviation tr := (full_nat_translation 0).
Lemma base x y z
 (nx:derives G (r (natrow x))) (ny:derives G (r (natrow y))) (nz:derives G (r (natrow z)))
 (empty:derives G (r (tr (iszero y)))) (output:derives G (r (Hw.Syntax.Eq (Var z) (Var x)))) :
 derives G (r (tr (sumrow x y z))).
Proof.
 apply pair;[exact nx|]. apply pair;[exact ny|]. apply pair;[exact nz|].
 apply implication_intro,source_ex_falso.
 eapply implication_elim;[apply here_rule|apply under,pair;assumption].
Qed.

Lemma swap_at_zero_operand x y z
 (edge:derives G (r (tr (sumrow x y z))))
 (empty:derives G (r (tr (iszero x)))) (output:derives G (r (Hw.Syntax.Eq (Var z) (Var y)))) :
 derives G (r (tr (sumrow y x z))).
Proof.
 pose proof (right _ _ _ edge) as second. apply base.
 - exact (left _ _ _ second).
 - exact (left _ _ _ edge).
 - exact (left _ _ _ (right _ _ _ second)).
 - exact empty.
 - exact output.
Qed.
End Row.

Definition column := hfm_prefix 2 (Imp (iszero 0) (sumrow 1 0 1)).
Definition diagonal_cells (a:Hw.Syntax.formula) := match a with
 | Hw.Syntax.Eq (Var 1) (Var 1) => false | Hw.Syntax.Eq _ _ => true | _ => false end.
Lemma column_stage_zero : ~inhabited (Transfer.closed_at (Transfer.classifier column 0 0)).
Proof. apply (ForwardTable.empty_at_zero diagonal_cells);[reflexivity|vm_compute;reflexivity]. Qed.
Definition column_family : Transfer.family (full_nat_translation 0 column).
Proof.
 apply (ForwardPrefix.compile 0 2). intros k G top c data env names.
 pose proof (names _ (or_introl eq_refl)) as near.
 pose proof (names _ (or_intror (or_introl eq_refl))) as far.
 apply implication_intro. apply base.
 - apply under. exact (left _ _ _ far).
 - apply under. exact (left _ _ _ near).
 - apply under. exact (left _ _ _ far).
 - apply here_rule.
 - apply under. exact (right _ _ _ far).
Defined.

Definition restricted := hfm_prefix 3 (Imp (sumrow 2 1 0)
 (Imp (iszero 2) (Imp (Hw.Syntax.Eq (Var 0)(Var 1)) (sumrow 1 2 0)))).
Definition restricted_witness m b : Transfer.closed_at (Transfer.classifier restricted m b).
Proof.
 apply DirectRTheorem7.Theorem7.effective_deduction.
 apply universal_intro,universal_intro,universal_intro,implication_intro.
 do 3 (apply universal_intro,implication_intro,implication_intro).
 do 3 apply implication_intro.
 eapply swap_at_zero_operand;[apply under,under,here_rule|apply under,here_rule|apply here_rule].
Defined.
Print Assumptions column_stage_zero.
Print Assumptions column_family.
Print Assumptions restricted_witness.
