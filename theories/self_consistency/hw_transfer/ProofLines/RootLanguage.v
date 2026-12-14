From Hw Require Import Theories.
From ProofLines Require Import FormulaTable PinnedReplay.

(** Querying the stored bit checks Hw's original language condition without
    recursively visiting all occurrences of the shared syntax. *)
Theorem built_root_language T prefix root db e :
  build T prefix = Some db -> Table.find root db = Some e ->
  target_value T prefix root = Some (tree e) /\
  language e = formula_wf T (tree e).
Proof.
  intros built found. split.
  - unfold target_value. now rewrite built, found.
  - exact (proj2 (build_coherent T prefix db built root e found)).
Qed.

Print Assumptions built_root_language.
Print Assumptions pinned_agreement.
