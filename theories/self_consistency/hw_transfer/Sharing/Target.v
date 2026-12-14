(** Interpret the actual PTS predicate matrix directly into each target.
    Extraction can interpret the same fold by lookups in a structural table. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas RelationalInterpretation
  FullNATInterpretation EAInterpretation SuperexponentialCut.
From PTSHw Require HWFormulaCodec HWFormulaC.

Section Matrix.
Context {X : Type} (leaf : formula -> X) (neg : X -> X) (arr : X -> X -> X) (univ : X -> X).

Fixpoint image (p : HWFormulaCodec.EA.pformula) (slot : nat -> nat) (anchor : nat) : X :=
  match p with
  | HWFormulaCodec.EA.Atom a => leaf (HWFormulaCodec.atom a slot)
  | HWFormulaCodec.EA.PBot => neg (leaf (Eq (Var anchor) (Var anchor)))
  | HWFormulaCodec.EA.PImp a b => arr (image a slot anchor) (image b slot anchor)
  | HWFormulaCodec.EA.PAnd a b => neg (arr (image a slot anchor) (neg (image b slot anchor)))
  | HWFormulaCodec.EA.POr a b => arr (neg (image a slot anchor)) (image b slot anchor)
  | HWFormulaCodec.EA.PAll b a =>
      univ (arr (leaf (le (Var 0) (Var (S (slot b))))) (image a (up_ren slot) (S anchor)))
  | HWFormulaCodec.EA.PEx b a =>
      neg (univ (arr (leaf (le (Var 0) (Var (S (slot b)))))
                     (neg (image a (up_ren slot) (S anchor)))))
  end.

Definition sentence p := univ (univ (neg (image p (fun i => i) 0))).
End Matrix.

Definition relativized_all I p := All (Imp (interp_domain I) p).
Lemma image_exact I p : forall slot anchor,
  image (translate I) Not Imp (relativized_all I) p slot anchor =
  translate I (HWFormulaCodec.matrix p slot anchor).
Proof.
  induction p; intros; cbn [image HWFormulaCodec.matrix And Or bounded_exists bounded_forall
    relativized_all translate ren_term]; rewrite ?IHp, ?IHp1, ?IHp2; reflexivity.
Qed.

Definition target I :=
  sentence (translate I) Not Imp (relativized_all I) HWFormulaC.CheckArith.A.

Lemma sentence_exact I p :
  sentence (translate I) Not Imp (relativized_all I) p =
  translate I (All (All (Not (HWFormulaCodec.matrix p (fun i => i) 0)))).
Proof. unfold sentence; rewrite image_exact; reflexivity. Qed.

Theorem zero_margin_exact :
  target (full_nat_interpretation 0) = full_nat_translation 0 HWFormulaC.encoded_C.
Proof. exact (sentence_exact _ _). Qed.

Theorem double_s_exact :
  target (ea_arithmetic_interpretation double_superexp_cut_template) =
  ea_double_superexp_translation HWFormulaC.encoded_C.
Proof. exact (sentence_exact _ _). Qed.

Print Assumptions zero_margin_exact.
Print Assumptions double_s_exact.
