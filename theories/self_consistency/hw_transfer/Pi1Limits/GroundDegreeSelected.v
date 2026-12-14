(** The bound also holds on the actual marks selected by any six-rule
    derivation of the normal refuter at its original grade. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels DegreePass OriginalEndpoint.
From CutTransfer Require Transfer.
From FiniteReflection Require Diagram.
From Pi1Limits Require Import GroundDegreeNormal GroundDegreeMarks.
Unset Implicit Arguments.

Definition funded {n} (G:telescope n) d := forall i, grade G i<=d.

Lemma neutral_grade n G s T g (J:@judgment n G s T g) : forall d,
 funded G d -> normalb (forget s)=true -> isLambda (forget s)=false -> g<=d.
Proof.
 induction J; intros d env normal neutral; try exact (env i); try lia; try discriminate.
 - change ((normalb (forget f) && normalb (forget u)) && negb (isLambda (forget f))=true) in normal.
   apply andb_true_iff in normal as [both notlam]. apply andb_true_iff in both as [fn un].
   apply negb_true_iff in notlam. pose proof (IHJ1 d env fn notlam). unfold rank in *; lia.
 - eapply IHJ; eassumption.
Qed.

Theorem selected_max n G s T g (J:@judgment n G s T g) : forall d,
 funded G d -> normalb (forget s)=true -> g<=d -> lambda_max (select J)<=d.
Proof.
 induction J; intros d env normal room; cbn [select lambda_max]; try lia.
 - apply andb_true_iff in normal as [_ bn]. apply Nat.max_lub; [exact room|].
   apply IHJ; [|exact bn|unfold rank in room; lia].
   intro i; dependent elimination i as [fzero|fsucc i]; cbn [grade fin_match].
   + unfold rank in room; lia.
   + exact (env i).
 - apply andb_true_iff in normal as [both notlam]. apply andb_true_iff in both as [fn un].
   apply negb_true_iff in notlam.
   pose proof (neutral_grade _ _ _ _ _ J1 d env fn notlam) as headroom.
   apply Nat.max_lub; [exact (IHJ1 d env fn headroom)|].
   apply IHJ2; [exact env|exact un|unfold rank in headroom; lia].
 - exact (IHJ d env normal room).
Qed.

Corollary refuter_selection b p k (bad:~Diagram.T.den k 0 p) s T
 (J:judgment empty s T (degree b p))
 (same:forget s=normal_proof (proj1_sig (@Transfer.refute b p k bad))) :
 lambda_max (select J)<=degree b p /\ Nat.max (head (select J)) (peak (select J))<=degree b p.
Proof.
 destruct (counterdiagram b p k bad) as [_ [_ [normal _]]].
 assert (cap:lambda_max (select J)<=degree b p).
 { apply selected_max; [intro i; inversion i|now rewrite same|apply Nat.le_refl]. }
 split; [exact cap|exact (Nat.le_trans _ _ _ (peak_bound (select J)) cap)].
Qed.

Print Assumptions selected_max.
Print Assumptions refuter_selection.
