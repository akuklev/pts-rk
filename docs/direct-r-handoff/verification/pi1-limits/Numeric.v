(** The Boolean flag fixes margin zero for 2S. The packets below contain an
    actual judgment of the original annotated PTS at every subsequent stage. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Hw Require Import Theories Hilbert HSetSemantics EAInterpretation FullNATInterpretation.
From CutTransfer Require Transfer.
From Pi1Reification Require Cuts.
From Pi1Limits Require DirectNumbers SecondOrderNumbers SecondOrderAxioms
  SecondOrderTests SecondOrderReplay SecondOrderBounds.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition tickets two (all : forall i proof : N, exists n out : nat,
    DirectNumbers.test two i proof n out = true)
    phi (ok : pi1_pred_sentenceb phi=true) (d : Provable TEA (Cuts.on_cut two phi)) :
  sigT (fun n : nat => sigT (fun b : nat => forall k, b <= k ->
     {t : Term nat 0 | @typ nat RankSorts 0 ε t
       (Transfer.classifier phi (if two then 0 else n) k)})) :=
  DirectNumbers.compile two all phi ok d.

Definition numerical_from_classical (classic : h_classical) two :
  forall i proof : N, exists n out : nat, DirectNumbers.test two i proof n out=true :=
  DirectNumbers.classically classic two.

Example comprehension_in_source p : SecondOrderReplay.proof (SecondOrderAxioms.comprehension p).
Proof. exists (SecondOrderAxioms.comprehension p :: nil). split.
 - constructor; constructor.
 - apply FOL.Deduction.FragmentND.Ctx. now left.
Qed.

Theorem numerical_readback q
   (deduction : SecondOrderReplay.proof
      (SecondOrderNumbers.all_num (SecondOrderNumbers.all_num
       (SecondOrderNumbers.ex_num (SecondOrderNumbers.ex_num (SecondOrderTests.encode q)))))) :
   forall i p, exists n w, SecondOrderTests.decide (SecondOrderBounds.env i p n w) q=true.
Proof. exact (SecondOrderBounds.realize q deduction). Qed.
Print Assumptions tickets.
Print Assumptions numerical_from_classical.
Print Assumptions comprehension_in_source.
Print Assumptions numerical_readback.

From FOL.Completeness Require Import TarskiCompleteness.
Module Concrete.
Import SecondOrderNumbers ListNotations.
#[local] Existing Instance functions.
#[local] Existing Instance predicates.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.
Local Abbreviation proves := (@FragmentND.prv functions predicates Core.falsity_on Core.class).
Definition number_at (t : term) : form := Core.atom number (one t).
Lemma introduce G p t : proves G (number_at t) ->
  proves G (Core.subst_form (Core.scons t Core.var) p) -> proves G (ex_num p).
Proof.
  intros numeric seen. apply FragmentND.II.
  pose proof (@FragmentND.AllE functions predicates Core.falsity_on Core.class
   (all_num (neg p) :: G) t (arr (number_at (var 0)) (neg p))
   ltac:(apply FragmentND.Ctx;now left)) as deny.
  eapply FragmentND.IE.
  - eapply FragmentND.IE; [exact deny|]. eapply FragmentNDFacts.Weak; [exact numeric|]. intros x h; now right.
  - eapply FragmentNDFacts.Weak; [exact seen|]. intros x h; now right.
Qed.
Module T := SecondOrderTests.
Module A := SecondOrderAxioms.
Definition product_check := T.eq_ (T.index 0) (T.mul (T.index 3) (T.index 2)).

Example product_deduction : SecondOrderReplay.proof (SecondOrderReplay.two_inputs (T.encode product_check)).
Proof.
  exists [number_at z; all_num (all_num (number_at (A.mul (var 0) (var 1)))); all_num (eqn (var 0) (var 0))].
  split.
  - repeat constructor.
  - apply FragmentND.AllI, FragmentND.II, FragmentND.AllI, FragmentND.II.
    eapply introduce with (t:=z); [apply FragmentND.Ctx; simpl; tauto|].
    match goal with |- proves ?G _ =>
      assert (product : proves G (all_num (all_num (number_at (A.mul (var 0) (var 1))))))
        by (apply FragmentND.Ctx; simpl; tauto);
      assert (refl : proves G (all_num (eqn (var 0) (var 0))))
        by (apply FragmentND.Ctx; simpl; tauto);
      assert (x : proves G (number_at (var 1))) by (apply FragmentND.Ctx;now right;left);
      assert (y : proves G (number_at (var 0))) by (apply FragmentND.Ctx;now left)
    end.
    pose proof (FragmentND.AllE (var 0) product) as at_y.
    pose proof (FragmentND.IE at_y y) as next.
    match type of next with proves ?G _ => change (proves G (all_num (number_at (A.mul (var 0) (var 1))))) in next end.
    pose proof (FragmentND.AllE (var 1) next) as at_x.
    pose proof (FragmentND.IE at_x x) as pair.
    eapply introduce with (t:=A.mul (var 1) (var 0)); [exact pair|].
    exact (FragmentND.IE (FragmentND.AllE (A.mul (var 1) (var 0)) refl) pair).
Qed.
Example multiply a b : exists c w, SecondOrderBounds.accepts product_check a b c w = true /\ w = a*b.
Proof.
  destruct (numerical_readback _ product_deduction a b) as (c & w & hit).
  exists c,w. split; [exact hit|]. now apply Nat.eqb_eq in hit.
Qed.
End Concrete.
Print Assumptions Concrete.product_deduction.
Print Assumptions Concrete.multiply.
