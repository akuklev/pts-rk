(** Compare an independent typing of a substituted subject with the tags
    obtained by ordinary simultaneous substitution. A future renaming in
    the variable clause allows the same hypothesis to pass under a binder. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require Import ExplicitJudgments.
From ManuscriptWeakHead Require Import TaggedSyntax.
From ManuscriptSourceDecoration Require Import SourceEquations Coherence.
Import ExplicitJudgments.ExplicitJudgments.
Local Abbreviation lookup := Context.index.

Definition aligned {m n} (G : Ctx nat m) (D : Ctx nat n) (r : Fin m -> Fin n) :=
  forall i, same (rename r (lookup G i)) (lookup D (r i)).

Definition assignment {m n} (G : Ctx nat m) (D : Ctx nat n)
  (s : Fin m -> Term nat n) (h : Fin m -> expr n) :=
  forall k (K : Ctx nat k) (r : Fin n -> Fin k), aligned D K r ->
  forall i v T (q : typ K v T), v = rename r (s i) ->
     (same (rename r (replace s (lookup G i))) T * (ren r (h i) = tag q))%type.

Lemma ren_id n (t : expr n) : ren (fun i=>i) t = t.
Proof.
  induction t; simpl; f_equal; auto; rewrite <-IHt2 at 2;
    apply ren_ext; intro i; dependent elimination i; reflexivity.
Qed.

Definition assignment_here m n (G : Ctx nat m) (D : Ctx nat n) s h
 (F : assignment G D s h) i T (q : typ D (s i) T) :
 (same (replace s (lookup G i)) T * (h i = tag q))%type.
Proof.
  assert (id : aligned D D (fun i=>i)) by (intro; rewrite rename_id; apply identical).
  destruct (F _ D (fun i=>i) id i _ T q (eq_sym (rename_id _))) as [E V].
  rewrite rename_id in E; rewrite ren_id in V; exact (E,V).
Defined.

Lemma lift_shift m n (s : Fin m -> Term nat n) t :
 replace (transpose s) (shift t) = shift (replace s t).
Proof. unfold shift; rewrite replace_rename,rename_replace; reflexivity. Qed.

Definition assignment_lift m n (G : Ctx nat m) (D : Ctx nat n) A s h :
 assignment G D s h -> assignment (Context.cons G A) (Context.cons D (replace s A)) (transpose s) (lift h).
Proof.
  intros F k K r H i; dependent elimination i as [fzero|fsucc i].
  - intros v T q e; subst v.
    change (same (rename r (replace (transpose s) (shift A))) T * (variable (r fzero) = tag q))%type.
    rewrite lift_shift; destruct (inspect _ _ _ _ q) as [L V].
    exact (compose (H fzero) L,eq_sym V).
  - intros v T q e. set (tail:=fun i=>r (fsucc i)).
    assert (M : aligned D K tail).
    { intro j; pose proof (H (fsucc j)) as L; change (same (rename r (shift (lookup D j))) (lookup K (r (fsucc j)))) in L.
      unfold shift in L; rewrite rename_comp in L; exact L. }
    change (v = rename r (shift (s i))) in e; unfold shift in e; rewrite rename_comp in e.
    destruct (F k K tail M i v T q e) as [L V].
    change (same (rename r (replace (transpose s) (shift (lookup G i)))) T *
            (ren r (ren fsucc (h i)) = tag q))%type.
    rewrite lift_shift; unfold shift; rewrite rename_comp,ren_ren; exact (L,V).
Defined.

Definition acted m n (s : Fin m -> Term nat n) A B (E : same A B) :
 same (replace s A) (replace s B).
Proof. unfold same,conv in *; rewrite !untagged_sub,!erase_sub; apply substituted,E. Defined.

Theorem compare_substitution m (G : Ctx nat m) t A (p : typ G t A) :
 forall n (D : Ctx nat n) s h (F : assignment G D s h) T (q : typ D (replace s t) T),
 (same (replace s A) T * (sub h (tag p) = tag q))%type.
Proof.
  induction p; intros k D s h F T q; pose proof (inspect _ _ _ _ q) as V.
  - destruct V as [E V]; split; [exact E|symmetry;exact V].
  - exact (assignment_here _ _ _ _ _ _ F i T q).
  - destruct V as [c [d [J [K [E V]]]]].
    destruct (IHp1 k D s h F _ J) as [AC TA].
    destruct (IHp2 _ _ _ _ (assignment_lift _ _ _ _ _ _ _ F) _ K) as [BD TB].
    apply sort_indices in AC,BD; subst c d; split; [exact E|].
    cbn [tag sub]; rewrite TA,TB; symmetry; exact V.
  - destruct V as [B' [c [d [J [K [P [E V]]]]]]].
    destruct (IHp1 k D s h F _ J) as [_ TA].
    destruct (IHp3 _ _ _ _ (assignment_lift _ _ _ _ _ _ _ F) _ P) as [BB TS].
    split; [|cbn [tag sub]; rewrite TA,TS; symmetry;exact V].
    exact (compose (pi_fields _ 0 0 _ _ _ _ (identical _) BB) E).
  - destruct V as [A' [B' [J [P [E V]]]]].
    destruct (IHp1 k D s h F _ J) as [FF TF], (IHp2 k D s h F _ P) as [_ TU].
    split; [|cbn [tag sub]; rewrite TF,TU; symmetry;exact V].
    destruct (product_fields _ 0 0 0 0 _ _ _ _ FF) as [[[_ _] _] BB].
    rewrite replace_subst; exact (compose (instantiated _ _ _ _ BB) E).
  - destruct (IHp k D s h F T q) as [K L]; split; [|exact L].
    exact (compose (reverse (acted _ _ s _ _ (original_equation _ _ _ _ _ e))) K).
Defined.

Lemma raw_as_renaming m n (r : Fin m -> Fin n) (s : Term nat m) :
 replace (fun i=>var (r i)) s = rename r s.
Proof. rewrite <- (replace_var (rename r s)) ; rewrite replace_rename; reflexivity. Qed.

Lemma tagged_as_renaming m n (r : Fin m -> Fin n) (s : expr m) :
 sub (fun i=>variable (r i)) s = ren r s.
Proof. rewrite <- (sub_vars _ (ren r s)) ; rewrite sub_ren; reflexivity. Qed.

Definition acted_renaming m n (r : Fin m -> Fin n) A B (E : same A B) :
 same (rename r A) (rename r B).
Proof. unfold same,conv in *; rewrite !untagged_ren,!erase_ren; apply renamed,E. Defined.

Definition variable_assignment m n (G : Ctx nat m) (D : Ctx nat n) f
 (base : aligned G D f) : assignment G D (fun i => var (f i)) (fun i=>variable (f i)).
Proof.
  intros k K r next i v T q e; subst v; destruct (inspect _ _ _ _ q) as [E V].
  rewrite raw_as_renaming.
  split; [exact (compose (acted_renaming _ _ r _ _ (base i)) (compose (next (f i)) E))|symmetry;exact V].
Defined.

Definition compare_at m (G : Ctx nat m) t A (p : typ G t A) n (D : Ctx nat n) s h
 (H : assignment G D s h) v T (q : typ D v T) (E : v = replace s t) :
 (same (replace s A) T * (sub h (tag p) = tag q))%type.
Proof. subst v; exact (compare_substitution m G t A p n D s h H T q). Defined.

Definition compare_renaming m (G : Ctx nat m) t A (p : typ G t A) n (D : Ctx nat n) r
 (H : aligned G D r) v T (q : typ D v T) (E : v = rename r t) :
 (same (rename r A) T * (ren r (tag p) = tag q))%type.
Proof.
  rewrite <- raw_as_renaming in E.
  pose proof (compare_at _ _ _ _ p _ _ _ _ (variable_assignment _ _ _ _ _ H) _ _ q E) as K.
  rewrite raw_as_renaming,tagged_as_renaming in K; exact K.
Defined.

Lemma replace_top_shift n (t u : Term nat n) : subst (shift t) u = t.
Proof. unfold shift,subst; rewrite replace_rename; apply replace_var. Qed.

Definition top_assignment n (G : Ctx nat n) u A (P : typ G u A) :
 assignment (Context.cons G A) G (fin_match u (@var nat n)) (fin_match (tag P) (@variable n)).
Proof.
  intros k K r H i; dependent elimination i as [fzero|fsucc j]; intros v T q e.
  - change (same (rename r (subst (shift A) u)) T * (ren r (tag P) = tag q))%type.
    rewrite replace_top_shift; exact (compare_renaming _ _ _ _ P _ _ _ H _ _ q e).
  - change (same (rename r (subst (shift (lookup G j)) u)) T * (variable (r j) = tag q))%type.
    rewrite replace_top_shift; subst v; destruct (inspect _ _ _ _ q) as [E V].
    exact (compose (H j) E,eq_sym V).
Defined.

Theorem beta_tags n (G : Ctx nat n) A t B u (body : typ (Context.cons G A) t B)
  (arg : typ G u A) T (contractum : typ G (subst t u) T) :
 (same (subst B u) T * (single (tag body) (tag arg) = tag contractum))%type.
Proof. exact (compare_substitution _ _ _ _ body _ _ _ _ (top_assignment _ _ _ _ arg) _ contractum). Defined.

Print Assumptions compare_substitution.
Print Assumptions compare_renaming.
Print Assumptions beta_tags.
