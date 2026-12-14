(** The right conjunct authenticates the final query row. It does not
    mention the list of checker clauses, so it can be priced separately. *)
From Stdlib Require Import NArith Lia Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticProgramTrace ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.
From DirectWitness Require Import Reading Observation.
From DirectAdmission Require Import Wire.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticProgramTrace.ArithmeticProgramTrace ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Open Scope N_scope.
Definition right_row F := match F with
 | PEx _ (PEx _ (PEx _ (PAnd _ row)))=>row | _=>PBot end.
Definition final_query := invoke BottomQuery [Var 0].
Definition fragment := right_row (predicate_trace [] final_query).
Lemma actual_fragment : right_row Published.A = fragment.
Proof. reflexivity. Qed.
Lemma included small i j k l r :
 cost small r <= cost small (PEx i (PEx j (PEx k (PAnd l r)))).
Proof. destruct small; cbn [cost]; unfold scan_cost,neg_cost,and_cost; lia. Qed.
Lemma fragment_lower small : length small fragment <= bytes (K small Published.A).
Proof.
 rewrite length_exact. unfold length. apply N.add_le_mono_l,N.mul_le_mono_l.
 apply included.
Qed.
Print Assumptions fragment_lower.

Definition first_clause F := match F with
 | PEx _ (PEx _ (PEx _ (PAnd (PAll _ (POr _ (POr c _))) _)))=>c | _=>PBot end.
Definition tree_clause := first_clause (predicate_trace [tree_node] final_query).
Lemma first_is_tree : first_clause Published.A = tree_clause.
Proof. reflexivity. Qed.
Lemma tree_included small i j k l a c rest r :
 cost small c <= cost small (PEx i (PEx j (PEx k (PAnd (PAll l (POr a (POr c rest))) r)))).
Proof. destruct small; cbn [cost]; unfold scan_cost,neg_cost,and_cost; lia. Qed.
Theorem tree_lower small : length small tree_clause <= bytes (K small Published.A).
Proof.
 rewrite length_exact. unfold length. apply N.add_le_mono_l,N.mul_le_mono_l.
 apply tree_included.
Qed.
Print Assumptions tree_lower.
