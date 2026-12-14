(** A closed arithmetic proof goes through the same compiler as the full
    certificate. A separate cyclic ledger has an inhabited counterexample. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWindow Require Import Window Replay Sequent Rule Proposition Sheet Ports Specialize.
Import Core CommonCodes E ListNotations.
Definition law := Eq(Add(Var 0)Zero)(Var 0).
Definition real : A.derives [] (And law law) := A.and_intro [] _ _
 (A.arithmetic [] _ (A.addition_zero(Var 0))) (A.arithmetic [] _ (A.addition_zero(Var 0))).
Definition tree := compile _ _ real.
Definition pair := compiled tree.
Definition target := K(labels tree)(layout tree 0).
Definition open_names : list sequent := [([],Bot)].
Definition open_rules : list wire := [([0],0)].
Definition open_K := K open_names open_rules.
Definition actual : reads [] Observer.zero_env(ledger open_names open_rules) := eq_refl.
Definition negative := port [] open_names open_rules actual.
Theorem positive : Typed ε (proj1_sig pair)target.
Proof. exact(proj2_sig pair). Qed.
Theorem refuter : Typed ε (proj1_sig negative)(Arrow open_K Bottom).
Proof. exact(proj2_sig negative). Qed.
Print Assumptions positive.
Print Assumptions refuter.
