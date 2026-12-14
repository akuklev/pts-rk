(** Open positive instance with independent original constructors for the
    family, operand, raised operand and result. Both input and result use
    genuine beta, symmetry and transitivity in their conversion certificates. *)
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require ExplicitProofChecker.
From ManuscriptSourceDecoration Require Import SourceCut Coherence SourceEquations.
From ManuscriptWeakHead Require Import CheckedEquations TaggedSyntax.
From ManuscriptFormationDepth Require Transform Replay.

Definition gamma := ε & (𝓤 2).
Definition extend_sort {n} (G : Ctx nat n) (w : E.wf G) j :=
 E.wf_extend G (𝓤 j) 0 (E.typ_sort G j w).
Definition base := extend_sort _ E.wf_empty 2.

Definition operand k : Term nat 1 := Π (𝓤 k) (var (fsucc fzero)).
Definition family i : Term nat 2 := Π (𝓤 i) (var (fsucc fzero)).
Definition raised k : Term nat 2 := Π (𝓤 k) (var (fsucc (fsucc fzero))).
Definition result i k : Term nat 1 := Π (𝓤 i) (raised k).

Definition operand_proof k : E.typ gamma (operand k) (𝓤 2) :=
 E.typ_product gamma _ _ 0 2 (E.typ_sort _ k base)
  (E.typ_variable _ (fsucc fzero) (extend_sort gamma base k)).
Definition family_proof i : E.typ (gamma & (𝓤 2)) (family i) (𝓤 2) :=
 let w := extend_sort gamma base 2 in
 E.typ_product _ _ _ 0 2 (E.typ_sort _ i w)
  (E.typ_variable _ (fsucc fzero) (extend_sort _ w i)).
Definition raised_proof i k : E.typ (gamma & (𝓤 i)) (raised k) (𝓤 2) :=
 let w := extend_sort gamma base i in
 E.typ_product _ _ _ 0 2 (E.typ_sort _ k w)
  (E.typ_variable _ (fsucc (fsucc fzero)) (extend_sort _ w k)).
Definition result_proof i k : E.typ gamma (result i k) (𝓤 2) :=
 E.typ_product _ _ _ 0 2 (E.typ_sort _ i base) (raised_proof i k).

Definition beta {n} (G : Ctx nat n) (w : E.wf G) :
 E.equal G (app (lam (𝓤 0) (𝓤 2)) (𝓤 0)) (𝓤 2) (𝓤 0) :=
 let v := extend_sort G w 0 in
 E.equal_beta G (𝓤 0) (𝓤 0) (𝓤 2) (𝓤 0) 0 0
  (E.typ_sort _ 0 w) (E.typ_sort _ 0 v) (E.typ_sort _ 2 v) (E.typ_sort _ 0 w).
Definition convert {n} {G : Ctx nat n} (w : E.wf G) {s} (p : E.typ G s (𝓤 2)) :=
 let e := beta G w in
 E.typ_conversion G s (𝓤 2) (𝓤 2) 0 p
  (E.equal_transitive G _ _ _ _ (E.equal_symmetric G _ _ _ e) e).
Definition argument k := convert base (operand_proof k).
Definition body i := convert (extend_sort gamma base 2) (family_proof i).
Definition independent i k := convert base (result_proof i k).

Lemma bare_shift k : shift (operand k) = raised k. Proof. reflexivity. Qed.
Lemma bare_cut i k : subst (family i) (operand k) = result i k. Proof. reflexivity. Qed.
Lemma changed k : shift (operand k) <> @Π nat 2 (𝓤 k) (var (fsucc fzero)).
Proof. discriminate. Qed.

Theorem independent_tags i k g (other : E.typ gamma (result i k) (𝓤 g)) :
  g = 2 /\ tag other = product 0 2 (sort i)
                 (product 0 2 (sort k) (variable (fsucc (fsucc fzero)))).
Proof.
 destruct (Coherence.compare _ _ _ _ (independent i k) _ _ other
   (fun j => identical _)) as [rank tags].
 split; symmetry; [exact (sort_indices _ _ _ rank)|exact tags].
Qed.
Definition heights i k :=
 (Transform.ht (body i), Transform.ht (argument k), Transform.ht (independent i k)).
Lemma prices i k : heights i k = (12,10,11).
Proof. reflexivity. Qed.
Theorem measured i k : Replay.receipt (body i) 12 * Replay.receipt (argument k) 10 *
 Replay.receipt (independent i k) 11.
Proof. split; [split|]; apply Replay.certify; exact (le_n _). Qed.
Print Assumptions independent_tags.
Print Assumptions measured.
