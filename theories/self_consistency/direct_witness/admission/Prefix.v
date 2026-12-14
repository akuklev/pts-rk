(** Compare the real trace with the same trace restricted to its first
    checker clauses. Every enclosing operation is monotone in wire cost. *)
From Stdlib Require Import Lists.List NArith Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticProgramTrace
 ArithmeticTraceSyntax ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerRules.
From DirectWitness Require Import Reading Observation.
From DirectAdmission Require Import Wire Output.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticProgramTrace.ArithmeticProgramTrace ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerRules.ArithmeticCheckerRules.
Local Open Scope N_scope.
Local Ltac monotone small := destruct small; unfold scan_cost,neg_cost,and_cost in *; lia.
Lemma program_prefix small P tail T b i rho w :
 cost small (flatten w rho (program_formula P T b i)) <=
 cost small (flatten w rho (program_formula (P++tail) T b i)).
Proof.
 induction P; cbn [List.app program_formula flatten cost].
 - destruct tail; [reflexivity|]. cbn [program_formula flatten cost].
   assert (2 <= weight (Machine.inv Machine.Id)-1) by (vm_compute; discriminate).
   monotone small.
 - monotone small.
Qed.
Lemma trace_prefix small P tail q :
 cost small (predicate_trace P q) <= cost small (predicate_trace (P++tail) q).
Proof.
 unfold predicate_trace,trace; cbn [flatten cost].
 match goal with |- context[cost _ (flatten ?w ?rho (program_formula P ?T ?b ?i))] =>
 pose proof (program_prefix small P tail T b i rho w) end. monotone small.
Qed.
Definition initial := [tree_node;children_nil;children_cons;binary_pair;code_bridge;proof_query;bottom_query].
Definition short_query := predicate_trace initial final_query.
Lemma initial_lower small : length small short_query <= bytes (K small Published.A).
Proof.
 rewrite length_exact. unfold length. apply N.add_le_mono_l,N.mul_le_mono_l.
 apply trace_prefix.
Qed.
Print Assumptions initial_lower.

Lemma prefix_measurements :
 length true short_query = 106095582193 /\
 length false short_query = 18665715602247599846246989980039593112817464793.
Proof. vm_compute; split; reflexivity. Qed.
Theorem compact_floor : 106095582193 <= bytes (K true Published.A).
Proof. rewrite <- (proj1 prefix_measurements); apply initial_lower. Qed.
Theorem original_floor :
 18665715602247599846246989980039593112817464793 <= bytes Reading.direct_classifier.
Proof. rewrite <- (proj2 prefix_measurements); apply (initial_lower false). Qed.
Print Assumptions compact_floor.
Print Assumptions original_floor.
