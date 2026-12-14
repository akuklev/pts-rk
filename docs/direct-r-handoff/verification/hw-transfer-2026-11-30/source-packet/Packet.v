(** A single bounded original checker holds every physical proof in a packet.
    Saving and reading preserve each proof code, including its provenance. *)
From SubstitutionBinders Require Import Ops.
From PTSrk.SelfConsistency Require Import ArithmeticFiniteSetActions ArithmeticOriginalModelExistence
  ArithmeticModelCarrier ArithmeticDomainDeductions ArithmeticHornModelSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.

Definition move (f : nat -> nat) := map (fun cj : term * term => (rn f (fst cj), rn f (snd cj))).

Fixpoint rows R Q (xs : list (term * term)) :=
  match xs with
  | [] => Eq Zero Zero
  | (c,j)::tail => And (fact R (Succ Q) Tree [c;j]) (rows R Q tail)
  end.

Definition capacity Q := ArithmeticFiniteSetActions.capacity (Succ Q).
Definition saved Q xs := BEx (capacity Q)
  (And (model (rn S Q) (Var 0) (Succ (rn S Q))) (rows (Var 0) (rn S Q) (move S xs))).

Lemma rows_ren R Q xs f :
  rename_formula f (rows R Q xs) = rows (rn f R) (rn f Q) (move f xs).
Proof. induction xs as [|[c j] xs ih]; cbn [rows move map fst snd rename_formula];
  [reflexivity|rewrite fact_rename, ih; reflexivity]. Qed.

Lemma saved_bounded Q xs : bounded (saved Q xs).
Proof.
  unfold saved. apply bounded_ex,bounded_and; [apply ArithmeticHornModelSubstitution.original_model_bounded|].
  generalize (move S xs). induction l as [|[c j] tail ih]; cbn [rows].
  - apply bounded_eq.
  - apply bounded_and; [apply fact_bounded|exact ih].
Qed.

Lemma save G Q xs (build : forall J f R, ArithmeticSourceModelWitnesses.extends G J f ->
  derives J (model (rn f Q) R (Succ (rn f Q))) -> derives J (rows R (rn f Q) (move f xs))) :
  derives G (saved Q xs).
Proof.
  unfold saved. eapply ex_elim; [apply (ArithmeticOriginalModelExistence.exists_model G Q (Succ Q))|].
  apply ArithmeticDomainDeductions.fresh_exists. apply and_intro; [eapply and_left; apply here|].
  apply and_intro; [eapply and_right; apply here|].
  apply (build _ S (Var 0)); [apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right; apply here].
Qed.

Lemma copy_rows G V Q R T xs
  (inc : derives G (Le V Q)) (source_model : derives G (model V R (Succ V)))
  (target_model : derives G (model Q T (Succ Q))) (input : derives G (rows R V xs)) :
  derives G (rows T Q xs).
Proof.
  induction xs as [|[c j] xs ih]; cbn [rows] in *; [apply eq_reflexivity|].
  apply and_intro; [exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc source_model target_model
    (and_left _ _ _ input))|apply ih; eapply and_right; exact input].
Qed.

Lemma read_packet G V Q T xs
  (inc : derives G (Le V Q)) (target_model : derives G (model Q T (Succ Q)))
  (input : derives G (saved V xs)) : derives G (rows T Q xs).
Proof.
  eapply ex_elim; [exact input|]. unfold shift_formula; rewrite rows_ren.
  match goal with |- derives (?H::?C) _ =>
    pose (mv := ArithmeticSourceModelWitnesses.under_binder G H);
    pose (pair := and_right _ _ _ (here C H)) end.
  pose proof (mv _ target_model) as target. rewrite model_rename in target.
  exact (copy_rows _ _ _ _ _ _ (mv _ inc) (and_left _ _ _ pair) target (and_right _ _ _ pair)).
Qed.
Print Assumptions saved_bounded.
Print Assumptions save.
Print Assumptions read_packet.
