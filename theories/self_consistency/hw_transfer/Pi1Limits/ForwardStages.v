(** Combine actual canonical inhabitants at their respective stages. The
    source occupant can be given directly, with no H deduction for it. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Interpretation_of_R Require DirectRStructural.
From Hw Require Import Theories Syntax Hilbert CertifiedProofSearch FullNATInterpretation.
From Robinson Require Import FiniteFold.
From FiniteReflection Require Reading.
From RankPrefix Require Bounded.
From CutTransfer Require Prefix Transfer.
From Pi1Limits Require ForwardMargins.
Import ListNotations FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Lemma apply_at i j b p q (ib:i<=b) (jb:j<=b) :
 @derives 0 [] (implication (Reading.close (Prefix.stage i) (Imp p q))
   (implication (Reading.close (Prefix.stage j) p)(Reading.close (Prefix.stage b) q))).
Proof.
 apply implication_intro,implication_intro.
 set (G:=[Reading.close (Prefix.stage j) p;Reading.close (Prefix.stage i)(Imp p q)]).
 assert (major:derives G (Reading.close (Prefix.stage i)(Imp p q))) by (apply under,here_rule).
 assert (minor:derives G (Reading.close (Prefix.stage j)p)) by apply here_rule.
 apply universal_intro,universal_intro,universal_intro,implication_intro.
 do 3 apply Bounded.fresh_body in major.
 do 3 apply Bounded.fresh_body in minor.
 eapply implication_elim.
 - eapply implication_elim;[exact (under _ _ _ major)|apply (Prefix.weaken_index i b ib),here_rule].
 - eapply implication_elim;[exact (under _ _ _ minor)|apply (Prefix.weaken_index j b jb),here_rule].
Qed.

Definition compose i j p q (edge:Transfer.closed_at (Transfer.diagram_type i (Imp p q)))
 (src:Transfer.closed_at (Transfer.diagram_type j p)) : Transfer.family q.
Proof.
 destruct edge as [f typed_f];destruct src as [x typed_x]. exists (Nat.max i j).
 intros b fits. destruct (DirectRTheorem7.Theorem7.effective_deduction _
    (apply_at i j b p q ltac:(lia) ltac:(lia))) as [rule typed].
 exists (PTSrk.Syntax.app (PTSrk.Syntax.app rule f) x).
 eapply DirectRStructural.Structural.arrow_application;[|exact typed_x].
 eapply DirectRStructural.Structural.arrow_application;[exact typed|exact typed_f].
Defined.

Definition at_larger_margin phi m n j (mn:m<=n) (ok:pi1_pred_sentenceb phi=true)
 (src:Transfer.closed_at (Transfer.classifier phi m j)) :
 Transfer.family (full_nat_translation n phi).
Proof.
 pose (pr:=certified_single_proof (ForwardMargins.monotone m n mn phi ok)).
 destruct (@Transfer.from_certificate (certificate pr) _ (certificate_ok pr)) as [i supply].
 exact (compose i j _ _ (supply i (Nat.le_refl i)) src).
Defined.
Print Assumptions apply_at.
Print Assumptions at_larger_margin.
