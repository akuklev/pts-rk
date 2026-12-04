(** Reference agreement ONLY: the internally constructed least singleton
    domain is the original omega_codes when the seed is empty. None of
    these native Ens lemmas is used to derive material iteration totality. *)
From ZFC Require Import Sets Axioms.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import BoundedFormulas MaterialSetTheory
  CountableCodes CodeUniverses BoundedCodeArithmetic.
From PTSrkBZCModel Require Import MaterialNumeralDomain.

Module NumeralDomainAgreement.
Module ND := MaterialNumeralDomain.MaterialNumeralDomain.
Module M := ND.M.
Module MC := ND.MC.
Module BC := ND.BC.
Import CodeUniverses.CodeUniverses.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).

Definition closed H z R := forall j, IN j H ->
  (EQ j z \/ exists i, IN i H /\ IN i R /\ EQ j (Sing i)) -> IN j R.
Lemma closed_formula_correct n (r : Fin n -> Ens) H z R :
  M.holds (MC.closedF ND.numeralStep (ND.parameters H z) H R) r <->
    closed (r H) (r z) (r R).
Proof.
  unfold MC.closedF; rewrite M.embed_bounded_correct, BC.closed_formula_correct.
  unfold BC.closed, BC.step, ND.numeralStep; cbn [BC.rule_holds].
  setoid_rewrite Bounded.singleton_correct.
  reflexivity.
Qed.

Lemma domain_formula_correct n (r : Fin n -> Ens) H Q z O :
  M.holds (ND.numeralsF H Q z O) r <->
    forall x, IN x (r O) <->
      IN x (r H) /\ forall R, IN R (r Q) -> closed (r H) (r z) R -> IN x R.
Proof.
  unfold ND.numeralsF, MC.leastF, MC.least_testF; cbn [M.holds M.iffF].
  assert (HC : forall x R, M.holds
    (MC.closedF ND.numeralStep
      (fun i => fsucc (fsucc (ND.parameters H z i))) (fsucc (fsucc H)) v0)
    (fin_match R (fin_match x r)) <-> closed (r H) (r z) R).
  { intros x R; change (M.holds
      (MC.closedF ND.numeralStep (ND.parameters (fsucc (fsucc H)) (fsucc (fsucc z)))
        (fsucc (fsucc H)) v0) (fin_match R (fin_match x r)) <-> closed (r H) (r z) R).
    apply closed_formula_correct. }
  setoid_rewrite HC; firstorder.
Qed.

Definition environment H O : Fin 4 -> Ens :=
  fin_match H (fin_match (Power H) (fin_match Vide
    (fin_match O (fun i : Fin 0 => match i with end)))).

Lemma omega_closed H : INC omega_codes H -> closed H Vide omega_codes.
Proof.
  intros HO j Hj [E |[i [Hi [HR E]]]].
  - apply omega_membership; exists 0; exact E.
  - apply (IN_sound_left (Sing i) j omega_codes (EQ_sym _ _ E)),
      singleton_in_omega; exact HR.
Qed.
Lemma omega_minimal H R : INC omega_codes H -> closed H Vide R -> INC omega_codes R.
Proof.
  intros HO HC x Hx; apply omega_membership in Hx as [n E].
  assert (HN : forall n, IN (numeral n) R).
  { intro k; induction k as [|k IH]; apply HC; [apply HO, numeral_in_omega | |apply HO, numeral_in_omega |].
    - left; apply EQ_refl.
    - right; exists (numeral k); split; [apply HO, numeral_in_omega |].
      split; [exact IH |apply EQ_refl]. }
  exact (IN_sound_left (numeral n) x R (EQ_sym _ _ E) (HN n)).
Qed.

Theorem original_omega_certificate H : INC omega_codes H ->
  M.holds (ND.numeralsF v0 v1 v2 v3) (environment H omega_codes).
Proof.
  intro HO; rewrite domain_formula_correct; cbn [environment fin_match].
  intro x; split.
  - intro HX; split; [apply HO; exact HX |].
    intros R HR HC; exact (omega_minimal H R HO HC x HX).
  - intros [HX HH]; apply (HH omega_codes); [apply INC_IN_Power; exact HO |apply omega_closed; exact HO].
Qed.

Theorem numeral_domain_same_set H O : INC omega_codes H ->
  M.holds (ND.numeralsF v0 v1 v2 v3) (environment H O) -> EQ O omega_codes.
Proof.
  intros HO Hcert.
  pose proof (proj1 (domain_formula_correct 4 (environment H O) v0 v1 v2 v3) Hcert) as HD.
  cbn [environment fin_match] in HD.
  apply INC_EQ.
  - intros x HX; destruct (proj1 (HD x) HX) as [_ HP].
    apply (HP omega_codes); [apply INC_IN_Power; exact HO |apply omega_closed; exact HO].
  - intros x HX; apply (proj2 (HD x)); split; [apply HO; exact HX |].
    intros R HR HC; exact (omega_minimal H R HO HC x HX).
Qed.

Print Assumptions original_omega_certificate.
Print Assumptions numeral_domain_same_set.
End NumeralDomainAgreement.
