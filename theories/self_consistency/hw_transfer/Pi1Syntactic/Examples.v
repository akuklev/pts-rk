From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Theories Hilbert LogicalCertificates FullNATInterpretation.
From Pi1Reflection Require StandardPart.
From CutTransfer Require Transfer.
From Pi1Syntactic Require Replay Compiler.
Import ListNotations.
Unset Implicit Arguments.

Definition uniqueness := Imp (Rel2 1 (Var 2) (Var 1))
 (Imp (Rel2 1 (Var 2) (Var 0)) (Eq (Var 1) (Var 0))).
Definition sentence := All (All (All uniqueness)).
Definition matrix := StandardPart.flat uniqueness.
Definition source := gen_certificate (gen_certificate (gen_certificate
 (logical_euclid (succ (Var 2)) (Var 1) (Var 0)) matrix) (All matrix)) (All (All matrix)).

Example accepted : pi1_pred_sentenceb sentence = true.
Proof. reflexivity. Qed.
Example source_ok : check_proof TEA source (StandardPart.flat sentence) = true.
Proof. reflexivity. Qed.

Definition actual : Transfer.family (full_nat_translation 0 sentence) :=
 Replay.zero_margin sentence source accepted source_ok eq_refl.

(** A bounded matrix using the remaining three operation graphs and a bounded
    variable. The compiler reads ordinary functional equalities at the leaves. *)
Definition graphs := All (Imp (le (Var 0) (Var 1))
  (Imp (Rel2 2 (Var 0) (Var 1))
    (Imp (Rel3 0 (Var 0) (Var 1) (Var 0)) (Rel3 1 (Var 1) (Var 0) (Var 1))))).
Definition graph_sentence := All (Imp graphs graphs).
Definition graph_proof := gen_certificate (logical_identity (StandardPart.flat graphs))
 (StandardPart.flat (Imp graphs graphs)).
Definition graph_family : Transfer.family (full_nat_translation 0 graph_sentence) :=
 Replay.zero_margin graph_sentence graph_proof eq_refl eq_refl eq_refl.

Definition measured :=
 match Replay.run 0 source (StandardPart.flat sentence) with
 | Some cert => (length cert, check_proof TH cert (full_nat_translation 0 sentence))
 | None => (0,false)
 end.
Eval vm_compute in measured.

Print Assumptions actual.
Print Assumptions graph_family.
