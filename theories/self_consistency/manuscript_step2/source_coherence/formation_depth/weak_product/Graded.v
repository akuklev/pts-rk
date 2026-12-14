(** The declaration supplying the new binder is itself an original proof.
    A conversion at either endpoint may have an arbitrary signed derivation. *)
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require ExplicitProofChecker.
From ManuscriptWeakHead Require Import TaggedSyntax CheckedEquations.
From ManuscriptSourceDecoration Require Import SourceCut SourceEquations Coherence Substitution.
From ManuscriptFormationDepth Require Transform Cut Replay.

Section Product.
Context {n} (G : Ctx nat n) (A : Term nat n) (B : Term nat (S n))
  (X : Term nat n) (i g : nat)
  (old : E.typ G (Π A B) (𝓤 g)) (declaration : E.typ G X (𝓤 i)).
Local Abbreviation next := (Context.cons G X).
Local Abbreviation raised := (shift (Π A B)).
Definition budget := S (Transform.ht declaration) + Transform.ht old.

(** The two component grades are retained before encoding, so both physical
    product fields use the same original [encode_nat] on both sides. *)
Theorem selected :
 {p : E.typ next raised (𝓤 g) &
  (Replay.receipt p budget *
   {a & {b & {domain : E.typ G A (𝓤 a) &
     {family : E.typ (Context.cons G A) B (𝓤 b) &
       ((g = Nat.max (S a) b) *
        (tag old = TaggedSyntax.product a b (tag domain) (tag family)) *
        (forall T (other : E.typ next raised T),
           tag other = TaggedSyntax.product a b
             (TaggedSyntax.ren fsucc (tag domain))
             (TaggedSyntax.ren (weak fsucc) (tag family))))%type}}}})%type}.
Proof.
 pose (dst := E.wf_extend G X i declaration).
 assert (thin : Cut.thin G next fsucc) by (intro j; reflexivity).
 destruct (Cut.rename_paid old fsucc thin dst) as [p paid].
 exists p; split; [apply Replay.certify; exact paid|].
 destruct (inspect _ _ _ _ old) as [a [b [domain [family [grade tags]]]]].
 exists a,b,domain,family; repeat split.
 - symmetry; exact (sort_indices _ _ _ grade).
 - exact tags.
 - intros T other.
   destruct (Substitution.compare_renaming _ _ _ _ old _ next fsucc
      (fun j => identical _) _ _ other eq_refl) as [_ moved].
   rewrite <-moved,tags; reflexivity.
Defined.
End Product.
Print Assumptions selected.
