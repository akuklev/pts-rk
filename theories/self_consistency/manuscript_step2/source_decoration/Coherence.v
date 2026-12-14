(** Contextual uniqueness of the two formation indices at every occurrence.
    The induction compares the written source typing proofs. Equations of
    function types are projected by applying a selector to their erasures. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import -(notations) Context.
From PTSrk.SelfConsistency Require Import ExplicitJudgments.
From ManuscriptWeakHead Require Import CheckedEquations TaggedSyntax.
From ManuscriptSourceDecoration Require Import SourceEquations.
Import ExplicitJudgments.ExplicitJudgments.

Fixpoint tag {n G t T} (D : @typ n G t T) : expr n :=
  match D with
  | typ_sort _ i _ => sort i
  | typ_variable _ i _ => variable i
  | typ_product _ _ _ a b F K => product a b (tag F) (tag K)
  | typ_lambda _ _ _ _ _ _ F _ P => abstraction (tag F) (tag P)
  | typ_application _ _ _ _ _ F A => application (tag F) (tag A)
  | typ_conversion _ _ _ _ _ P _ => tag P
  end.

Definition view {n} (G : Ctx nat n) (t T : Term nat n) (v : expr n) :=
  match t with
  | 𝓤 i => (same (𝓤 0) T * (v = sort i))%type
  | var i => (same (Context.index G i) T * (v = variable i))%type
  | Π A B => {a & {b & {F : typ G A (𝓤 a) & {K : typ (Context.cons G A) B (𝓤 b) &
      (same (𝓤 (Nat.max (S a) b)) T * (v = product a b (tag F) (tag K)))%type}}}}
  | lam A t => {B & {a & {b & {F : typ G A (𝓤 a) & {K : typ (Context.cons G A) B (𝓤 b) &
      {P : typ (Context.cons G A) t B & (same (Π A B) T * (v = abstraction (tag F) (tag P)))%type}}}}}}
  | app f u => {A & {B & {F : typ G f (Π A B) & {P : typ G u A &
      (same (subst B u) T * (v = application (tag F) (tag P)))%type}}}}
  end.

Definition convert_view n (G : Ctx nat n) t A B v (E : same A B) :
  view G t A v -> view G t B v.
Proof.
  destruct t; cbn [view].
  - intros [L V]; exact (compose L E,V).
  - intros [a [b [F [K [L V]]]]]; exists a,b,F,K; exact (compose L E,V).
  - intros [L V]; exact (compose L E,V).
  - intros [C [a [b [F [K [P [L V]]]]]]]; exists C,a,b,F,K,P; exact (compose L E,V).
  - intros [C [K [F [P [L V]]]]]; exists C,K,F,P; exact (compose L E,V).
Defined.

Definition inspect n (G : Ctx nat n) t T (d : typ G t T) : view G t T (tag d).
Proof.
  induction d; cbn [view tag]; try solve [split; [apply identical|reflexivity]].
  - exists a,b,d1,d2; split; [apply identical|reflexivity].
  - exists B,a,b,d1,d2,d3; split; [apply identical|reflexivity].
  - exists A,B,d1,d2; split; [apply identical|reflexivity].
  - eapply convert_view; [exact (original_equation _ _ _ _ _ e)|exact IHd].
Defined.

Definition corresponding {n} (G D : Ctx nat n) :=
  forall i, same (Context.index G i) (Context.index D i).

Lemma extend_same n (G D : Ctx nat n) A :
  corresponding G D -> corresponding (Context.cons G A) (Context.cons D A).
Proof.
  intros C i; dependent elimination i as [fzero|fsucc i]; simpl.
  - apply identical.
  - apply shifted,C.
Defined.

Theorem compare n (G : Ctx nat n) s T (p : typ G s T) :
  forall (D : Ctx nat n) U (q : typ D s U), corresponding G D ->
    (same T U * (tag p = tag q))%type.
Proof.
  induction p; intros D U q C; pose proof (inspect _ _ _ _ q) as V.
  - destruct V as [E V]; split; [exact E|symmetry;exact V].
  - destruct V as [E V]; split; [exact (compose (C i) E)|symmetry;exact V].
  - destruct V as [c [d [F [K [E V]]]]].
    destruct (IHp1 D _ F C) as [AC TA].
    destruct (IHp2 _ _ K (extend_same _ _ _ _ C)) as [BD TB].
    apply sort_indices in AC,BD; subst c d; split; [exact E|].
    cbn [tag]; rewrite TA,TB; symmetry; exact V.
  - destruct V as [B' [c [d [F [K [P [E V]]]]]]].
    destruct (IHp1 D _ F C) as [_ TA].
    destruct (IHp3 _ _ P (extend_same _ _ _ _ C)) as [BB TS].
    split; [|cbn [tag]; rewrite TA,TS; symmetry;exact V].
    exact (compose (pi_fields _ 0 0 _ _ _ _ (identical _) BB) E).
  - destruct V as [A' [B' [F [P [E V]]]]].
    destruct (IHp1 D _ F C) as [FF TF].
    destruct (IHp2 D _ P C) as [_ TU].
    split; [|cbn [tag]; rewrite TF,TU; symmetry;exact V].
    destruct (product_fields _ 0 0 0 0 _ _ _ _ FF) as [[[_ _] _] BB].
    exact (compose (instantiated _ _ _ _ BB) E).
  - destruct (IHp D U q C) as [K L]; split; [|exact L].
    exact (compose (reverse (original_equation _ _ _ _ _ e)) K).
Defined.

Corollary unique_tags n (G : Ctx nat n) t A B (p : typ G t A) (q : typ G t B) :
 tag p = tag q.
Proof. exact (snd (compare _ _ _ _ p _ _ q (fun i => identical _))). Qed.

Print Assumptions inspect.
Print Assumptions compare.
Print Assumptions unique_tags.
