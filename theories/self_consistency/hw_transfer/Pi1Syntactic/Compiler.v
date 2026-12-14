(** Direct induction on an ordinary functional EA Hilbert derivation.
    The input filter selects source axiom instances; all modus ponens and
    generalization references retain their ordinary meaning. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Theories Hilbert LogicalCertificates TheoryHilbertContext
 TheoryPropositionalSeeds CertifiedProofSearch FullNATInterpretation HInterpretation.
From Pi1Reflection Require StandardPart.
From Pi1Syntactic Require Graphs Successor.
From CutTransfer Require Transfer.
Import ListNotations.
Unset Implicit Arguments.

Definition supported a :=
  match a with
  | LK _ _ | LS _ _ _ | LC _ _ | LAllDist _ _ | LVacuous _ => true
  | LEqRefl (Var _) | LEqEuclid (Var _) (Var _) (Var _)
  | LEqEuclid (Fn1 0 (Var _)) (Var _) (Var _) => true
  | _ => false
  end.

Definition admitted a := if supported a then axiom_formula TEA a else None.

Lemma logical_leaf m a p (ok : admitted a = Some p) :
  Provable TH (Graphs.image m p).
Proof.
  unfold admitted in ok; destruct (supported a) eqn:core; [|discriminate].
  unfold axiom_formula in ok.
  destruct (raw_axiom TEA a) as [q|] eqn:raw; [|discriminate].
  apply guard_some in ok as [_ <-].
  destruct a; try discriminate; cbn [raw_axiom] in raw; inversion raw; subst; clear raw.
  - apply object_checker_sound with (d:=logical_k (Graphs.image m p) (Graphs.image m q0)).
    apply check_logical_k; apply Graphs.image_language.
  - apply object_checker_sound with (d:=logical_s (Graphs.image m p) (Graphs.image m q0) (Graphs.image m r)).
    apply check_logical_s; apply Graphs.image_language.
  - apply object_checker_sound with (d:=logical_c (Graphs.image m p) (Graphs.image m q0)).
    apply check_logical_c; apply Graphs.image_language.
  - apply object_checker_sound with (d:=relativized_all_dist (h_nat_minus_template m) (Graphs.image m p) (Graphs.image m q0)).
    apply check_relativized_all_dist; auto using h_nat_minus_template_language, Graphs.image_language.
  - change (Provable TH (Imp (Graphs.image m p) (All (Imp (h_nat_minus_template m) (Graphs.image m (ren S p)))))).
    rewrite Graphs.image_ren. eapply object_checker_sound.
    apply check_relativized_vacuous; auto using h_nat_minus_template_language, Graphs.image_language.
  - destruct a; try discriminate. exact (D_Ax (LEqRefl (Var n)) eq_refl).
  - destruct a as [i|i|f x|f x y]; try discriminate.
    + destruct b,c; try discriminate. exact (D_Ax (LEqEuclid (Var i) (Var n) (Var n0)) eq_refl).
    + destruct f,x,b,c; try discriminate. apply Successor.image_functional.
Qed.

Theorem derive m p (h : derives admitted p) : Provable TH (Graphs.image m p).
Proof.
  induction h.
  - eapply logical_leaf; exact H.
  - exact (D_MP IHh1 IHh2).
  - apply D_Gen. apply theory_context_empty_provable,theory_context_weaken;
      [apply h_nat_minus_template_language|now apply TC_theorem].
Qed.

Definition line_supported (l : line axiom_tag) :=
  match reason l with Ax a => supported a | _ => true end.

Lemma line_test seen l :
 check_line admitted seen l = (line_supported l && check_line (axiom_formula TEA) seen l).
Proof.
  destruct l as [p [a|i j|i]]; cbn [line_supported check_line reason claim]; auto.
  unfold admitted; destruct (supported a); reflexivity.
Qed.

Lemma lines_test cert : forall seen, check_lines admitted seen cert =
  (forallb line_supported cert && check_lines (axiom_formula TEA) seen cert).
Proof.
  induction cert as [|l rest ih]; intro seen; [reflexivity|].
  cbn [check_lines forallb]; rewrite line_test,ih.
  destruct (line_supported l), (check_line (axiom_formula TEA) seen l),
    (forallb line_supported rest); reflexivity.
Qed.

Lemma certificate_test cert p :
 check admitted cert p = (forallb line_supported cert && check_proof TEA cert p).
Proof. unfold check_proof,check; rewrite lines_test,andb_assoc; reflexivity. Qed.

Theorem target m phi cert (syntax : formula_wf TPred phi = true)
    (source : check_proof TEA cert (StandardPart.flat phi) = true)
    (leaves : forallb line_supported cert = true) :
    Provable TH (full_nat_translation m phi).
Proof.
  rewrite <- (Graphs.retract phi syntax).
  apply (derive m), (check_sound admitted cert).
  now rewrite certificate_test,leaves,source.
Qed.

Definition family phi cert (syntax : pi1_pred_sentenceb phi = true)
    (source : check_proof TEA cert (StandardPart.flat phi) = true)
    (leaves : forallb line_supported cert = true) :
    Transfer.family (full_nat_translation 0 phi).
Proof.
  unfold pi1_pred_sentenceb in syntax; repeat rewrite andb_true_iff in syntax.
  pose (checked := certified_single_proof (target 0 phi cert (proj1 (proj1 syntax)) source leaves)).
  exact (@Transfer.from_certificate (certificate checked) _ (certificate_ok checked)).
Defined.

Print Assumptions logical_leaf.
Print Assumptions derive.
Print Assumptions target.
Print Assumptions family.
