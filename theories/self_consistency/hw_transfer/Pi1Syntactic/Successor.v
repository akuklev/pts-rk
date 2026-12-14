(** Extensionality of sets discharges the functional successor instance of
    the ordinary EA equality axiom in the public graph interpretation. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories HilbertContext MM0PrimitiveLogic
 HInterpretation FullNATInterpretation.
From Pi1Syntactic Require Graphs.
Import ListNotations.
Unset Implicit Arguments.

Lemma conjoin G p q (hp : h_context_derives G p) (hq : h_context_derives G q) :
 h_context_derives G (And p q).
Proof.
  pose proof (h_context_language hp) as wp; pose proof (h_context_language hq) as wq.
  apply mmc_not_intro; [cbn; now rewrite wp,wq|].
  eapply mmc_contradiction; [apply mmc_context_cons; exact hq| |reflexivity].
  eapply HC_mp; [apply HC_assumption; [now left|cbn; now rewrite wp,wq]|now apply mmc_context_cons].
Qed.

Definition edge i j := successor (Var i) (Var j).

Theorem functional i j k :
 Provable TH (Imp (edge i j) (Imp (edge i k) (Eq (Var j) (Var k)))).
Proof.
  apply h_context_empty_provable, h_context_deduction; [reflexivity|].
  apply h_context_deduction; [reflexivity|].
  eapply HC_mp; [apply mmc_iff_right, HC_theorem; exact (D_Ax (HExt (Var j) (Var k)) eq_refl)|].
  apply HC_generalize.
  set (G := map (ren S) [edge i k;edge i j]).
  assert (point : forall v, In (edge i v) [edge i k;edge i j] ->
    h_context_derives G (Iff (mem (Var 0) (Var (S v)))
       (Or (Eq (Var 0) (Var (S i))) (mem (Var 0) (Var (S i)))))).
  { intros v member.
    pose proof (@HC_assumption G (ren S (edge i v)) (in_map (ren S) _ _ member) eq_refl) as lifted.
    exact (h_context_all_elim (Var 0) lifted eq_refl). }
  pose proof (point j (or_intror (or_introl eq_refl))) as left.
  pose proof (point k (or_introl eq_refl)) as right.
  apply conjoin; eapply h_context_compose;
    [exact (mmc_iff_left left)|exact (mmc_iff_right right)|
     exact (mmc_iff_left right)|exact (mmc_iff_right left)].
Qed.

Lemma image_functional m i j k :
 Provable TH (Graphs.image m (Imp (Eq (succ (Var i)) (Var j))
   (Imp (Eq (succ (Var i)) (Var k)) (Eq (Var j) (Var k))))).
Proof. exact (functional i j k). Qed.

Print Assumptions functional.
