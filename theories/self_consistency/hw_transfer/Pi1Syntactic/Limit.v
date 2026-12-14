(** The supported EA axiom instances hold in the one-element structure with
    empty relations. Its order diagonal fails even though ordinary EA proves
    the diagonal and the canonical translation has a closed family. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories FullNATInterpretation.
From PTSrk.SelfConsistency Require ArithmeticOrderDeductions.
From PTSHw Require HWDeduction HWArithmetic.
From Pi1Reflection Require StandardPart.
From CutTransfer Require Transfer.
From FiniteArithmetic Require UniversalOrder.
From Pi1Syntactic Require Compiler.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint singleton (p : formula) : bool :=
  match p with
  | Eq _ _ => true
  | Rel1 _ _ | Rel2 _ _ _ | Rel3 _ _ _ _ => false
  | Imp a b => implb (singleton a) (singleton b)
  | Not a => negb (singleton a)
  | All a => singleton a
  end.

Lemma singleton_ren p : forall rho, singleton (ren rho p) = singleton p.
Proof.
  induction p; intro rho; cbn; try reflexivity;
    now rewrite ?IHp1, ?IHp2, ?IHp.
Qed.

Lemma supported_axiom a p (ok : Compiler.admitted a = Some p) :
  singleton p = true.
Proof.
  unfold Compiler.admitted in ok.
  destruct (Compiler.supported a) eqn:supported; [|discriminate].
  unfold axiom_formula in ok.
  destruct (raw_axiom TEA a) as [q|] eqn:raw; [|discriminate].
  apply guard_some in ok as [_ <-].
  destruct a; try discriminate; cbn [raw_axiom] in raw;
    inversion raw; subst; cbn [singleton]; try reflexivity.
  - destruct (singleton p), (singleton q0); reflexivity.
  - destruct (singleton p), (singleton q0), (singleton r); reflexivity.
  - destruct (singleton p), (singleton q0); reflexivity.
  - destruct (singleton p), (singleton q0); reflexivity.
  - rewrite singleton_ren. destruct (singleton p); reflexivity.
Qed.

Theorem supported_sound p (derivation : derives Compiler.admitted p) :
  singleton p = true.
Proof.
  induction derivation as [a p ok|p q major im minor ip|p body ih].
  - exact (supported_axiom a p ok).
  - cbn [singleton] in im. now rewrite ip in im.
  - exact ih.
Qed.

Definition sentence := UniversalOrder.sentence 1 0 0.

Lemma accepted : pi1_pred_sentenceb sentence = true.
Proof. reflexivity. Qed.

Lemma ordinary : Provable TEA (StandardPart.flat sentence).
Proof.
  apply D_Gen. exact (HWDeduction.closed_proof _
    (ArithmeticOrderDeductions.ArithmeticOrderDeductions.reflexive []
      (HWArithmetic.Source.Var 0))).
Qed.

Theorem no_supported_certificate :
  ~ exists cert, check_proof TEA cert (StandardPart.flat sentence) = true /\
                 forallb Compiler.line_supported cert = true.
Proof.
  intros [cert [source supported]].
  assert (ok : check Compiler.admitted cert (StandardPart.flat sentence) = true)
    by now rewrite Compiler.certificate_test, supported, source.
  discriminate (supported_sound _ (check_sound _ _ _ ok)).
Qed.

Definition canonical : Transfer.family (full_nat_translation 0 sentence) :=
  UniversalOrder.diagonal 1 0 0.

Print Assumptions supported_sound.
Print Assumptions accepted.
Print Assumptions ordinary.
Print Assumptions no_supported_certificate.
Print Assumptions canonical.
