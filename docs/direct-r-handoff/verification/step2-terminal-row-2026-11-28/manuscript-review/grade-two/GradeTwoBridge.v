(** A closed grade-two beta whose contractum is active-normal but whose
    lambda annotation and dependent product still need a full greedy pass. *)
From PTSrk Require Import -(notations) Syntax Context Typing Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Greedy.

Local Notation "G ⊢ t ∶ T" := (@Typing.typ nat RankSorts _ G t T)
  (at level 70, t at next level).

Definition U {n} : Term nat n := 𝓤 0.
Definition D {n} : Term nat n := Π U U.
Definition F {n} : Term nat n := Π D D.
Definition I {n} : Term nat n := lam U (var fzero).
Definition J : Term nat 0 := lam D (var fzero).
Definition G := cons ε F.

(** In context f : D → D, A = (f I) U, t = λ z:A.z, C = Π z:A.A. *)
Definition A : Term nat 1 := app (app (var fzero) I) U.
Definition t := lam A (var fzero).
Definition C := Π A (shift A).
Definition root (s : Term nat 1) := app (lam F s) J.

(** Manuscript active positions: descend into application children and
    lambda bodies. A product has no active children. *)
Fixpoint active_normal {n} (s : Term nat n) : bool :=
  match s with
  | lam _ b => active_normal b
  | app f u => ((active_normal f && active_normal u) && negb (isLambda f))%bool
  | _ => true
  end.

Lemma D_formed n (ctx : Ctx nat n) : ctx ⊢ D ∶ 𝓤 1.
Proof. apply (typ_Π 0 0 1); [constructor | constructor | ]; reflexivity. Qed.
Lemma F_formed n (ctx : Ctx nat n) : ctx ⊢ F ∶ 𝓤 2.
Proof. apply (typ_Π 1 1 2); [apply D_formed | apply D_formed | reflexivity]. Qed.
Lemma I_typed n (ctx : Ctx nat n) : ctx ⊢ I ∶ D.
Proof. apply (typ_λ 0); [constructor; reflexivity | exact (typ_var fzero)]. Qed.
Lemma J_typed : ε ⊢ J ∶ F.
Proof. apply (typ_λ 1); [apply D_formed | exact (typ_var fzero)]. Qed.
Lemma A_formed : G ⊢ A ∶ U.
Proof.
  change (G ⊢ A ∶ subst U U). apply (typ_app U); [ | constructor; reflexivity].
  change (G ⊢ app (var fzero) I ∶ subst D I).
  apply (typ_app D); [exact (typ_var fzero) | apply I_typed].
Qed.
Lemma C_formed : G ⊢ C ∶ 𝓤 1.
Proof.
  apply (typ_Π 0 0 1); [apply A_formed | | reflexivity].
  exact (weakening RankSorts A U A A_formed).
Qed.
Lemma t_typed : G ⊢ t ∶ C.
Proof. apply (typ_λ 0); [apply A_formed | exact (typ_var fzero)]. Qed.

Lemma G_well_formed : @wf nat RankSorts 1 G.
Proof. exact (wf_cons 2 wf_empty (F_formed 0 ε)). Qed.

Theorem original_inputs :
  (ε ⊢ F ∶ 𝓤 2) /\ (ε ⊢ J ∶ F) /\
  (G ⊢ t ∶ C) /\ (G ⊢ C ∶ 𝓤 1) /\
  normalb (@F 0) = true /\ normalb J = true /\ normalb t = true /\ normalb C = true.
Proof.
  repeat split; auto using F_formed, J_typed, t_typed, C_formed.
Qed.

Theorem closed_roots :
  (ε ⊢ root t ∶ subst C J) /\ (ε ⊢ root C ∶ 𝓤 1).
Proof.
  split.
  - apply (typ_app F); [apply (typ_λ 2); auto using F_formed, t_typed | exact J_typed].
  - change (ε ⊢ root C ∶ subst (𝓤 1) J).
    apply (typ_app F); [apply (typ_λ 2); auto using F_formed, C_formed | exact J_typed].
Qed.

Theorem grade_two_annotation_bridge :
  greedy (root t) = subst t J /\ greedy (root C) = subst C J /\
  active_normal (subst t J) = true /\ active_normal (subst C J) = true /\
  normalb (subst t J) = false /\ normalb (subst C J) = false /\
  greedy (subst t J) = I /\ greedy (subst C J) = D /\
  rounds 3 (root t) = I /\ rounds 3 (root C) = D /\
  normalb (@I 0) = true /\ normalb (@D 0) = true /\
  (ε ⊢ I ∶ D) /\ (ε ⊢ D ∶ 𝓤 1).
Proof. repeat split; auto using I_typed, D_formed. Qed.

Print Assumptions G_well_formed.
Print Assumptions original_inputs.
Print Assumptions closed_roots.
Print Assumptions grade_two_annotation_bridge.
