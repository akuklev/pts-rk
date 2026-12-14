(** Keep the two directions of use separate on closed predicate sentences. *)
From Stdlib Require Import Lists.List NArith.NArith.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require DirectRCommonCodes.
From Hw Require Import Syntax Hilbert Theories EAInterpretation HSetSemantics.
From CutTransfer Require Ground Transfer.
Import ListNotations.
Local Open Scope nat_scope.
Definition reflexive := All (Eq (Var 0) (Var 0)).
Definition distinct := Ground.sentence [0;1] (Eq (Var 0) (Var 1)).

Lemma proved_on cut : formula_wf TEA cut = true ->
  Provable TEA (RelationalInterpretation.translate (ea_arithmetic_interpretation cut) reflexive).
Proof.
  intro syntax. apply D_Gen. eapply D_MP.
  - refine (D_Ax (LK (Eq (Var 0) (Var 0)) _) _).
    unfold axiom_formula, guard; cbn [raw_axiom formula_wf]; rewrite syntax; reflexivity.
  - exact (D_Ax (LEqRefl (Var 0)) eq_refl).
Qed.

Definition positive_double (classic : h_classical) :=
  @Transfer.double_cut classic reflexive eq_refl (@proved_on double_superexp_cut_template eq_refl).
Definition positive_single (classic : h_classical) :=
  @Transfer.single_cut classic reflexive eq_refl (@proved_on SuperexponentialCut.superexp_cut_template eq_refl).

Example negative_all (classic : h_classical) margin index :
  Transfer.closed_at (DirectRCommonCodes.CommonCodes.Arrow
    (Transfer.classifier distinct margin index) DirectRCommonCodes.CommonCodes.Bottom).
Proof.
  exact (@Ground.refuter classic margin index [0;1] (Eq (Var 0) (Var 1))
    (B_Eq _ _) eq_refl eq_refl (fun impossible => N.neq_0_succ 0 impossible)).
Defined.
Print Assumptions positive_double.
Print Assumptions positive_single.
Print Assumptions negative_all.
