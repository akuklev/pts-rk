From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From ModelQuery Require World Syntax Physical.
From ModelData Require QueryColumn QuerySeparation.
From ModelChoice Require Virtual Choice.
From SelectedModel Require Arithmetic.
From Algebraic Require Admission Selection.
Import ListNotations FirstOrder FunctionalSyntax.
Module Q := ModelQuery.Syntax.

(** The same predicate as the ordinal counterexample, on the strengthened bank.
    One output column answers every element of the selected domain. *)
Lemma equality_slice {n} G (b:term n) xs (chosen:Admission.report G b xs)
 (a u:term n) (base:derives G(less_equal a(Admission.bank xs 0)))
 (parameter:derives G(less_equal u(Admission.bank xs 0))) :
 derives G (QueryColumn.answer (Admission.bank xs) (Q.atom Physical.same 0 1) [u] a).
Proof.
 pose (w:=World.W n G (Admission.bank xs)).
 destruct (Admission.certificates G b xs chosen) as [_ [gates slices]].
 apply (QuerySeparation.run w _ [u] a gates slices).
 - cbn;lia.
 - intros i _; exact (Admission.cofinal G b xs chosen i).
 - intros t h; destruct h as [<-|bad]; [exact parameter|contradiction].
 - exact base.
Qed.

Lemma positive_membership {n} (bank:nat->term n) (u a y x:term n) :
 QueryColumn.point bank (Q.atom Physical.same 0 1) [u] a y x =
 iff (Q.pred bank Physical.member x y)
   (conjunction (Q.pred bank Physical.member x a) (equal x u)).
Proof. reflexivity. Qed.

Lemma successor_side A : In A (Arithmetic.axioms (Choice.law Admission.criterion 18)) ->
 derives [] (implication (Virtual.closed (Choice.law Admission.criterion 18)) A).
Proof. exact (Selection.closed_arithmetic A). Qed.

Print Assumptions equality_slice.
Print Assumptions positive_membership.
Print Assumptions successor_side.
