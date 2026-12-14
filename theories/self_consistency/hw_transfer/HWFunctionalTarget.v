(** Working with an exact Hw functional target inside the project's EA.
    The round trip is an object-theory equivalence, for arbitrary open formulas. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories TheoryHilbertContext EAHilbertDelta0.
From PTSHw Require Import HWArithmetic HWContext HWDeduction.
Import ListNotations.

Fixpoint read_term (t : term) : Source.term :=
  match t with
  | Var i => Source.Var i | Fn0 _ => Source.Zero
  | Fn1 0 a => Source.Succ (read_term a) | Fn1 _ a => Source.Exp (read_term a)
  | Fn2 0 a b => Source.Add (read_term a) (read_term b)
  | Fn2 _ a b => Source.Mul (read_term a) (read_term b)
  end.

Fixpoint read_formula (p : formula) : Source.formula :=
  match p with
  | Eq a b => Source.Eq (read_term a) (read_term b)
  | Rel2 _ a b => Source.Le (read_term a) (read_term b)
  | Imp a b => Source.Imp (read_formula a) (read_formula b)
  | Not a => Source.Not (read_formula a)
  | All a => Source.All (read_formula a)
  | _ => Source.Bot
  end.

Lemma term_roundtrip t : term_wf TEA t = true -> encode_term (read_term t) = t.
Proof.
  induction t as [i|[|i]|[|[|i]] a ih|[|[|i]] a ha b hb]; cbn; try discriminate;
    intro w; try apply andb_true_iff in w as [wa wb]; simpl in *;
    rewrite ?ha, ?hb, ?ih by assumption; reflexivity.
Qed.

Lemma negation_as_implication p : formula_wf TEA p = true ->
  eamm_equivalent (Imp p falsum) (Not p).
Proof.
  intro hp; split; apply theory_context_empty_provable; apply theory_context_deduction.
  - cbn; now rewrite hp.
  - apply negative; [exact hp|]. eapply TC_mp; [apply under, first; cbn; now rewrite hp|now apply first].
  - exact hp.
  - apply theory_context_deduction; [exact hp|]. eapply clash;
      [now apply first|apply under, first; exact hp|reflexivity].
Qed.

Theorem formula_roundtrip p : formula_wf TEA p = true ->
  eamm_equivalent (encode (read_formula p)) p.
Proof.
  induction p as [a b|r a|[|r] a b|r a b c|a ha b hb|p ih|p ih]; intro w;
    cbn in w; try discriminate; cbn [read_formula encode Source.Not].
  - apply andb_true_iff in w as [wa wb]; rewrite !term_roundtrip by assumption.
    apply eamm_equivalent_refl; cbn; now rewrite wa, wb.
  - apply andb_true_iff in w as [wa wb]; rewrite !term_roundtrip by assumption.
    apply eamm_equivalent_refl; cbn; now rewrite wa, wb.
  - apply andb_true_iff in w as [wa wb]; apply eamm_equivalent_imp; [apply ha|apply hb]; assumption.
  - eapply eamm_equivalent_trans; [apply negation_as_implication, language|].
    apply eamm_equivalent_not, ih, w.
  - apply eamm_equivalent_all, ih, w.
Qed.

(** A proof in the project's calculus at the decoded exact target can be used
    directly by the Hw certificate checker. *)
Theorem at_exact_target p (wp : formula_wf TEA p = true)
    (d : A.derives [] (read_formula p)) : Provable TEA p.
Proof. exact (D_MP (proj1 (formula_roundtrip p wp)) (closed_proof _ d)). Qed.
Print Assumptions formula_roundtrip.
Print Assumptions at_exact_target.
