(** The one open object-EA lemma needed by the generic syntax proof for
    each of the published guards. Index 0 is the larger element. *)
From Hw Require Import Syntax Theories Hilbert EAHilbertSubstitution SuperexponentialCut EAInterpretation.
From Pi1Reflection Require StandardPart.
From Pi1Syntactic Require Restriction.
Unset Implicit Arguments.

Definition predicate two := if two:bool then double_superexp_cut_formula else superexp_cut_formula.
Definition initial two :=
 Imp (predicate two (Var 0)) (Imp (le (Var 1) (Var 0)) (predicate two (Var 1))).

Lemma rename_guard two rho i : ren rho (predicate two (Var i)) = predicate two (Var (rho i)).
Proof. destruct two; [apply double_superexp_cut_ren|apply superexp_cut_formula_ren]. Qed.

Theorem ordinary_to_cut two (closure : Provable TEA (initial two)) phi
  (syntax : pi1_pred_sentenceb phi=true) (ea : Provable TEA (StandardPart.flat phi)) :
  Provable TEA ((if two then ea_double_superexp_translation else ea_superexp_translation) phi).
Proof.
  assert (wf : forall i, formula_wf TEA (predicate two (Var i)) = true).
  { intros i; destruct two; [apply double_superexp_cut_language|apply superexp_cut_formula_language];reflexivity. }
  assert (down : forall i j, Provable TEA
      (Imp (predicate two (Var j)) (Imp (le (Var i) (Var j)) (predicate two (Var i))))).
  { intros i j. pose (rho := fun n : nat => match n with 0 => j | S _ => i end).
    pose proof (@ea_provable_renaming _ rho closure) as proof.
    unfold initial in proof. cbn [ren] in proof. rewrite !rename_guard in proof. exact proof. }
  pose proof (Restriction.restrict (fun i => predicate two (Var i)) wf
     (rename_guard two S) down phi syntax ea) as proved.
  destruct two;exact proved.
Qed.
Print Assumptions ordinary_to_cut.
