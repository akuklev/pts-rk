(** A finite Henkin-table obstruction for a single fixed PTSe test suite.
    Closure values can depend on annotated syntax and the entire environment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From FiniteSoundness Require Import RankOneTests.
Import ListNotations.

Definition env n := Fin n -> nat.
Definition empty : env 0 := fun i => match i with end.
Definition put {n} (r : env n) x : env (S n) := fin_match x r.

Section Tables.
Variables (sort : nat -> nat) (pi : nat -> (nat -> nat) -> nat)
          (closure : forall n, env n -> Term nat n -> Term nat (S n) -> nat)
          (run : nat -> nat -> nat) (member : nat -> nat -> Prop).
Local Infix "∋" := member (at level 70).
Local Abbreviation D := (sort 0).
Local Abbreviation U := (sort 1).

Fixpoint value {n} (r : env n) (t : Term nat n) : nat :=
  match t with
  | 𝓤 i => sort i
  | var i => r i
  | Π A B => pi (value r A) (fun x => value (put r x) B)
  | lam A b => closure _ r A b
  | app f x => run (value r f) (value r x)
  end.
Fixpoint valid {n} (G : Ctx nat n) : env n -> Prop :=
  match G with
  | ε => fun _ => True
  | cons H A => fun r => valid H (fun i => r (fsucc i)) /\
                          member (value (fun i => r (fsucc i)) A) (r fzero)
  end.
Lemma extend_valid {n} G (A : Term nat n) r x :
  valid G r -> value r A ∋ x -> valid (G & A) (put r x).
Proof. now split. Qed.

(** Beta is tested only at these particular well-typed lambda occurrences
    and only on arguments admitted by their annotated domains. *)
Definition beta_at {n} (r : env n) (t : Term nat n) :=
  match t with
  | lam A b => forall x, value r A ∋ x ->
      run (value r (lam A b)) x = value (put r x) b
  | _ => True
  end.

Definition fits_suite :=
  forall t, In t suite -> forall r, valid (context t) r ->
    member (value r (classifier t)) (value r (subject t)) /\ beta_at r (subject t).
Hypothesis fits : fits_suite.
Ltac listed := cbv [suite In]; tauto.
Ltac read_test cert r V := exact (proj1 (fits (Test cert) ltac:(listed) r V)).
Ltac read_beta cert r V := exact (proj2 (fits (Test cert) ltac:(listed) r V)).

Definition row a := pi D (fun _ => a).
Definition const_value a x := value (put (put empty a) x) constant_point.
Definition lift_value a f := value (put (put empty a) f) lifted.
Definition proj_value := value empty projection.

Lemma d_self : D ∋ D. Proof. read_test zero_sort empty I. Qed.
Lemma u_small : D ∋ U. Proof. read_test one_sort empty I. Qed.
Lemma bottom_code : U ∋ value empty Bot. Proof. read_test bottom_type empty I. Qed.
Lemma first_code : U ∋ row D. Proof. read_test first_type empty I. Qed.
Lemma test_types a : U ∋ a -> valid types (put empty a).
Proof. intro H; now split. Qed.
Lemma test_points a x : U ∋ a -> a ∋ x -> valid points (put (put empty a) x).
Proof. intros; apply extend_valid; auto using test_types. Qed.
Lemma test_functions a f : U ∋ a -> row a ∋ f -> valid functions (put (put empty a) f).
Proof. intros; apply extend_valid; auto using test_types. Qed.

Lemma next_code a : U ∋ a -> U ∋ row a.
Proof. intro H; read_test product_step (put empty a) (test_types a H). Qed.
Lemma constant_member a x : U ∋ a -> a ∋ x -> row a ∋ const_value a x.
Proof. intros H X; read_test constants (put (put empty a) x) (test_points _ _ H X). Qed.
Lemma constant_beta a x : U ∋ a -> a ∋ x -> forall d, D ∋ d -> run (const_value a x) d = x.
Proof. intros H X; read_beta constants (put (put empty a) x) (test_points _ _ H X). Qed.
Lemma projection_member : row (row D) ∋ proj_value.
Proof. read_test projections empty I. Qed.
Lemma projection_beta d e : D ∋ d -> D ∋ e -> run (run proj_value d) e = d.
Proof.
  intros H K.
  pose proof (proj2 (fits (Test projections) ltac:(listed) empty I) d H) as F.
  change (run proj_value d = value (put empty d) (subject (Test inner_projection))) in F.
  rewrite F. exact (proj2 (fits (Test inner_projection) ltac:(listed) (put empty d)
    (extend_valid ε ground empty d I H)) e K).
Qed.
Lemma lift_member a f : U ∋ a -> row a ∋ f -> row (row a) ∋ lift_value a f.
Proof. intros H F; read_test lift_function (put (put empty a) f) (test_functions _ _ H F). Qed.
Lemma lift_beta a f d e : U ∋ a -> row a ∋ f -> D ∋ d -> D ∋ e ->
  run (run (lift_value a f) d) e = run f d.
Proof.
  intros H F Hd He. set (r := put (put empty a) f).
  pose proof (test_functions _ _ H F) as V.
  pose proof (proj2 (fits (Test lift_function) ltac:(listed) r V) d Hd) as L.
  change (run (lift_value a f) d = value (put r d) (subject (Test inner_lift))) in L.
  rewrite L. exact (proj2 (fits (Test inner_lift) ltac:(listed) (put r d)
    (extend_valid functions ground r d V Hd)) e He).
Qed.

(** U0:U0 supplies one small value. If U1 and U0 coincide, the code of
    the literal Bottom itself supplies a second whenever Bottom is empty. *)
Lemma two_small (no_bottom : forall x, ~ value empty Bot ∋ x) :
  exists d, D ∋ d /\ D <> d.
Proof.
  destruct (Nat.eq_dec D U) as [eq|ne]; [|exists U; auto using u_small].
  exists (value empty Bot); split; [rewrite eq; apply bottom_code|].
  intro same; apply (no_bottom D); rewrite <- same; apply d_self.
Qed.

Lemma distinct_constants a xs : U ∋ a -> Forall (member a) xs -> NoDup xs ->
  NoDup (map (const_value a) xs).
Proof.
  intros A F N; induction N as [|x xs N ND IH]; cbn; constructor.
  - inversion F as [|? ? Hx Hxs]; subst.
    intro inside; apply in_map_iff in inside as [y [E Hin]].
    apply N; replace x with y; [assumption|].
    apply (f_equal (fun z => run z D)) in E; cbv beta in E.
    apply Forall_forall with (x:=y) in Hxs; [|assumption].
    change (run (const_value a y) D = run (const_value a x) D) in E.
    rewrite (constant_beta a y A Hxs D d_self), (constant_beta a x A Hx D d_self) in E; congruence.
  - apply IH; inversion F; assumption.
Qed.

(** One step adjoins the old nonconstant function to all the constants.
    The lifted function stays nonconstant by two typed beta applications. *)
Theorem arbitrarily_wide d (Hd : D ∋ d) (diff : D <> d) k :
  exists a f xs, U ∋ a /\ row a ∋ f /\ run f D <> run f d /\
    Forall (member a) xs /\ NoDup xs /\ length xs = k.
Proof.
  induction k as [|k [a [f [xs [A [F [sep [M [N width]]]]]]]]].
  - exists (row D), proj_value, []; repeat split; auto using first_code, projection_member; try constructor.
    intro E; apply (f_equal (fun g => run g D)) in E; cbv beta in E.
    rewrite !projection_beta in E by auto using d_self; contradiction.
  - exists (row a), (lift_value a f), (f :: map (const_value a) xs).
    split; [now apply next_code|]. split; [now apply lift_member|]. split.
    + intro E; apply sep; apply (f_equal (fun g => run g D)) in E; cbv beta in E.
      now rewrite !lift_beta in E by auto using d_self.
    + split.
      * constructor; [exact F|]. apply Forall_forall; intros z H.
        apply in_map_iff in H as [x [<- Hx]]; apply constant_member; [exact A|].
        now apply (proj1 (Forall_forall _ _) M).
      * split; [|cbn; now rewrite length_map, width]. constructor; [|now apply distinct_constants].
        intros Hin; apply in_map_iff in Hin as [x [eq Hx]].
        apply sep; rewrite <- eq; rewrite !constant_beta; auto using d_self.
        all: now apply (proj1 (Forall_forall _ _) M).
Qed.

Theorem no_finite_table bound (cap : forall a x, U ∋ a -> a ∋ x -> x < bound) :
  ~ (forall x, ~ value empty Bot ∋ x).
Proof.
  intro B; destruct (two_small B) as [d [Hd diff]].
  destruct (arbitrarily_wide d Hd diff (S bound)) as [a [f [xs [A [_ [_ [M [N len]]]]]]]].
  assert (inc : incl xs (seq 0 bound)).
  { intros x Hx; apply in_seq; split; [lia|eapply cap; [exact A|]].
    now apply (proj1 (Forall_forall _ _) M). }
  pose proof (NoDup_incl_length N inc); rewrite len, length_seq in *; lia.
Qed.

Corollary no_finite_listing (xs : list nat)
    (cover : forall a x, U ∋ a -> a ∋ x -> In x xs) :
  ~ (forall x, ~ value empty Bot ∋ x).
Proof.
  apply (no_finite_table (S (list_max xs))); intros a x A H.
  pose proof (proj1 (list_max_le xs _) (Nat.le_refl _)) as M.
  apply Nat.lt_succ_r; exact (proj1 (Forall_forall _ _) M x (cover a x A H)).
Qed.
(** For a decidable coded table, scan its bounded row for an actual
    inhabitant of the denotation of the original Bottom. *)
Definition bounded_bottom_witness bound
    (cap : forall a x, U ∋ a -> a ∋ x -> x < bound)
    (test_bottom : forall x, {value empty Bot ∋ x} + {~ value empty Bot ∋ x}) :
    {x | x < bound /\ value empty Bot ∋ x}.
Proof.
  set (hit := fun x => if test_bottom x then true else false).
  destruct (find hit (seq 0 bound)) as [x|] eqn:E.
  - exists x; apply find_some in E as [present yes].
    apply in_seq in present; split; [lia|].
    unfold hit in yes; destruct (test_bottom x); congruence.
  - exfalso; apply (no_finite_table bound cap); intros x H.
    pose proof (cap _ _ bottom_code H) as lt.
    assert (present : In x (seq 0 bound)) by (apply in_seq; lia).
    pose proof (find_none _ _ E x present) as N.
    unfold hit in N; destruct (test_bottom x); congruence.
Defined.
End Tables.

Print Assumptions arbitrarily_wide.
Print Assumptions no_finite_table.
Print Assumptions no_finite_listing.
Print Assumptions bounded_bottom_witness.
