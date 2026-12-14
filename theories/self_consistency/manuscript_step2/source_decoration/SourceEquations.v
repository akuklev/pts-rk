(** The untagged erasure in the source-coherence lemma of section 10.
    Every equality operation returns a checked original raw certificate. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ExplicitJudgments.
From ManuscriptWeakHead Require Import TaggedSyntax CheckedEquations.
Import ExplicitJudgments.ExplicitJudgments.

Fixpoint untagged {n} (s : Term nat n) : expr n :=
  match s with
  | 𝓤 i => sort i
  | Π A B => product 0 0 (untagged A) (untagged B)
  | var i => variable i
  | lam A t => abstraction (untagged A) (untagged t)
  | app f u => application (untagged f) (untagged u)
  end.

Lemma untagged_ren m (s : Term nat m) : forall n (f : Fin m -> Fin n),
  untagged (rename f s) = ren f (untagged s).
Proof. induction s; intros; simpl; f_equal; auto. Qed.

Lemma untagged_sub m (s : Term nat m) : forall n (f : Fin m -> Term nat n),
  untagged (replace f s) = sub (fun i => untagged (f i)) (untagged s).
Proof.
  induction s; intros; simpl; f_equal; auto;
    rewrite IHs2; apply sub_ext; intro i; dependent elimination i; simpl; auto; unfold shift; apply untagged_ren.
Qed.

Lemma untagged_single n (B : Term nat (S n)) u :
  untagged (subst B u) = single (untagged B) (untagged u).
Proof.
  unfold subst,single; rewrite untagged_sub; apply sub_ext; intro i; dependent elimination i; reflexivity.
Qed.

Definition same {n} (s t : Term nat n) := conv (untagged s) (untagged t).

Definition pi_fields n a b (A C : Term nat n) (B D : Term nat (S n))
  (L : equation A C) (R : equation B D) : equation (pi_code a b A B) (pi_code a b C D).
Proof.
  unfold pi_code,tuple,abs. apply lambda_body.
  exact (compose (operator _ (operand _ (renamed fsucc L)))
                 (operand _ (renamed fsucc (lambda_body _ R)))).
Defined.

Definition original_equation n (G : Ctx nat n) s t T (e : equal G s t T) : same s t.
Proof.
  induction e; unfold same,conv in *; cbn [untagged erase] in *.
  - apply identical.
  - exact (reverse IHe).
  - exact (compose IHe1 IHe2).
  - rewrite untagged_single,erase_single; apply contract.
  - apply pi_fields; assumption.
  - apply lambda_body; assumption.
  - exact (compose (operator _ IHe1) (operand _ IHe2)).
  - exact IHe1.
Defined.

Definition sort_indices n i j (e : @same n (𝓤 i) (𝓤 j)) : i = j.
Proof.
  unfold same,conv in e; cbn [untagged erase] in e; unfold universe in e.
  pose (left := project1 n (𝓤 sort_mark) (𝓤 (index i)) (𝓤 (index 0)) (𝓤 dummy) (𝓤 dummy)).
  pose (right := project1 n (𝓤 sort_mark) (𝓤 (index j)) (𝓤 (index 0)) (𝓤 dummy) (𝓤 dummy)).
  exact (index_separation observed_constants n i j
    (compose (reverse left) (compose (operator (selector (field1 n)) e) right))).
Qed.

Definition instantiated n (A B : Term nat (S n)) (u : Term nat n) (e : same A B) :
  same (subst A u) (subst B u).
Proof. unfold same,conv in *; rewrite !untagged_single,!erase_single; apply substituted,e. Defined.

Definition shifted n (A B : Term nat n) (e : same A B) : same (shift A) (shift B).
Proof. unfold same,conv,shift in *; rewrite !untagged_ren,!erase_ren; apply renamed,e. Defined.

Print Assumptions original_equation.
Print Assumptions sort_indices.
