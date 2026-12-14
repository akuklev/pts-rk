(** Raw de Bruijn slots 0..21 are the three banks and funding frame,
    22..36 are elimination registers, and 37..52 are physical wires. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticFormulaScopes ArithmeticClauseFormula.
From ManuscriptPassRounds Require Import RoundLogic.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticClauseFormula.ArithmeticClauseFormula.
Definition banks (z:env):=z.
Definition application (z:env)i:=z(22+i).
Definition wires (z:env)i:=z(37+i).
Definition arity:=53.

(** An invariant under renaming each index above the block has no free
    occurrence there. The induction handles the binders in checker models. *)
Lemma term_support n rho t (fixed:forall i,rho i=i->i<n)(same:rename_term rho t=t):term_bound t<=n.
Proof.
 induction t;cbn [rename_term]in same;cbn [term_bound];try injection same as a b;try injection same as a;
 first[apply fixed;congruence|lia|apply IHt;assumption|apply Nat.max_lub;[apply IHt1|apply IHt2];assumption].
Qed.
Lemma lifted n rho(fixed:forall i,rho i=i->i<n):forall i,lift_rename rho i=i->i<S n.
Proof. intros [|i] eq;[lia|cbn [lift_rename]in eq;injection eq as e;specialize(fixed _ e);lia]. Qed.
Lemma support A:forall n rho,(forall i,rho i=i->i<n)->rename_formula rho A=A->ArithmeticFormulaScopes.formula_scope n A.
Proof.
 induction A;intros n rho fixed same;cbn [rename_formula]in same;cbn [ArithmeticFormulaScopes.formula_scope];
 try solve[exact I|injection same as x y;split;[eapply term_support; eassumption|eapply term_support;eassumption]|
 injection same as x y;split;[eapply IHA1|eapply IHA2];eassumption|
 injection same as x;eapply IHA;[apply lifted,fixed|exact x]].
Qed.
Definition bump n i:=if i <? n then i else S i.
Lemma bump_fixed n i:bump n i=i->i<n.
Proof. unfold bump;destruct(i <? n)eqn:lt;[apply Nat.ltb_lt in lt;auto|lia]. Qed.
Lemma block_scope k:forall n A,ArithmeticFormulaScopes.formula_scope(k+n)A->
 ArithmeticFormulaScopes.formula_scope n(ArithmeticQuantifierBlocks.alls k A).
Proof. induction k;intros n A h;[exact h|apply IHk;rewrite Nat.add_succ_r;exact h]. Qed.
