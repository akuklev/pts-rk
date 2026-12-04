(** Strength of the generic selector used by the reference model.
    This is an Ens-level equivalence of EXPLICIT principles, not a material
    BZ deduction or a proof that the restricted PTS model implies Choice. *)
From ZFC Require Import Sets Axioms Cartesian.
From PTSrkModel Require Import SetFunctions SetApplication CountableDichotomy.

Module ChoiceAudit.

Definition subset_selectors := forall X, exists c, subset_choice X c.

Theorem subset_selectors_imply_family_choice : subset_selectors -> family_choice.
Proof.
  intros HS A Hne.
  destruct (HS (Union A)) as [c HC].
  exists (graph A (apply_set c)).
  apply dependent_product_introduction.
  - intros x y E; apply apply_set_extensional; [apply EQ_refl |exact E].
  - intros Y HY; apply HC.
    + apply INC_IN_Power; intros y Hy; eapply IN_Union; eassumption.
    + apply Hne; exact HY.
Qed.

Theorem subset_selectors_iff_family_choice : subset_selectors <-> family_choice.
Proof.
  split; [apply subset_selectors_imply_family_choice |
    exact subset_choice_from_family_choice].
Qed.

Print Assumptions subset_selectors_imply_family_choice.
Print Assumptions subset_selectors_iff_family_choice.
End ChoiceAudit.
