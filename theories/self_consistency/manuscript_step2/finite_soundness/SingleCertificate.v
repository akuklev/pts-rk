(** Place the fixed open judgments under one root of the numerical checker. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ExplicitRuleCodes StructuralCodes ProofBinaryCodec.
From PTSrk.NormalizationComplexity Require Bounds.
From FiniteSoundness Require Import RankOneTests FiniteHenkin.
Import ListNotations.
Module P := ExplicitProofChecker.ExplicitProofChecker.

Definition leaf t := P.quote_typing (derivation t).
Inductive occurs (c : code) : code -> Prop :=
| at_root : occurs c c
| at_child r ps p : In p ps -> occurs c p -> occurs c (P.node r ps).

Lemma left_child c r x y : occurs c x -> occurs c (P.node r [x;y]).
Proof. intro H; eapply at_child; [now left|exact H]. Qed.
Lemma right_child c r x y : occurs c y -> occurs c (P.node r [x;y]).
Proof. intro H; eapply at_child; [right; now left|exact H]. Qed.
Lemma third_child c r x y z : occurs c z -> occurs c (P.node r [x;y;z]).
Proof. intro H; eapply at_child; [do 2 right; now left|exact H]. Qed.
Lemma fourth_child c r x y z v : occurs c v -> occurs c (P.node r [x;y;z;v]).
Proof. intro H; eapply at_child; [do 3 right; now left|exact H]. Qed.

Record enclosure {n} (G : Ctx nat n) (c : code) := Enclosure {
  term : Term nat n; ty : Term nat n; rank : nat;
  typed : E.typ G term ty; formed : E.typ G ty (𝓤 rank);
  encloses : occurs c (P.quote_typing typed)
}.
Arguments Enclosure {n G c term ty rank} typed formed encloses.
Arguments typed {_ _ _} _.
Arguments formed {_ _ _} _.
Arguments encloses {_ _ _} _.
Definition start {n G t A} (d : @E.typ n G t A) k (a : E.typ G A (𝓤 k)) :=
  Enclosure d a (at_root (P.quote_typing d)).
Definition abstract_one {n} {G : Ctx nat n} {A a c} (dom : E.typ G A (𝓤 a))
    (e : enclosure (G & A) c) : enclosure G c.
Proof.
  destruct e as [t B b d f occ].
  refine (Enclosure (E.typ_lambda G A B t a b dom f d)
    (E.typ_product G A B a b dom f) _).
  apply third_child; exact occ.
Defined.

Record item := Item { original : test; closed : enclosure ε (leaf original) }.
Ltac formation := cbv [types points functions identity_type first second ground arrow shift rename weak fin_match]; certify.
Ltac close_in G q :=
  let G' := eval hnf in G in
  lazymatch G' with
  | ε => exact q
  | ?H & ?A => let k := rank_of H A in
    let dom := constr:(ltac:(formation) : E.typ H A (𝓤 k)) in
    let outer := constr:(abstract_one dom q) in close_in H outer
  end.
Ltac enclose d :=
  refine (Item (Test d) _);
  let T := type of d in lazymatch T with E.typ ?G ?t ?A =>
    let k := rank_of G A in
    let f := constr:(ltac:(formation) : E.typ G A (𝓤 k)) in
    let q := constr:(start d k f) in close_in G q
  end.

Definition items : list item.
Proof.
  refine [ _;_;_;_;_;_;_;_;_;_;_;_;_;_ ].
  - enclose zero_sort.
  - enclose one_sort.
  - enclose bottom_type.
  - enclose first_type.
  - enclose product_step.
  - enclose constants.
  - enclose projections.
  - enclose lift_function.
  - enclose inner_projection.
  - enclose inner_lift.
  - enclose family.
  - enclose second_type.
  - enclose at_first.
  - enclose at_second.
Defined.
Lemma same_suite : map original items = suite. Proof. reflexivity. Qed.

(** The beta equation (lambda x:A. U0) t = U0 carries the enclosed typing
    of t as its fourth real premise. Symmetry and transitivity let all the
    closed beta equations share one fixed judgment. *)
Definition marker (i : item) : E.equal ε ground ground ground.
Proof.
  destruct i as [orig [t A a d f occ]].
  pose (sort_in := E.typ_sort (ε & A) 0 (E.wf_extend ε A a f)).
  pose (beta := E.equal_beta ε A ground ground t a 0 f sort_in sort_in d).
  exact (E.equal_transitive ε ground (app (lam A ground) t) ground ground
    (E.equal_symmetric ε _ _ ground beta) beta).
Defined.
Lemma marker_contains i : occurs (leaf (original i)) (P.quote_equality (marker i)).
Proof. destruct i as [orig [t A a d f occ]]; apply right_child, fourth_child; exact occ. Qed.

Fixpoint join (xs : list item) : E.equal ε ground ground ground :=
  match xs with
  | [] => E.equal_reflexive ε ground ground zero_sort
  | i::ys => E.equal_transitive ε ground ground ground ground (marker i) (join ys)
  end.
Lemma joined xs i : In i xs -> occurs (leaf (original i)) (P.quote_equality (join xs)).
Proof. induction xs as [|j xs IH]; intro H; [contradiction|].
  destruct H as [<-|H]; [apply left_child, marker_contains|apply right_child, IH, H]. Qed.

Definition marked_sort := E.typ_conversion ε ground ground ground 0 zero_sort (join items).
Definition root : E.typ ε Bot (𝓤 1) :=
  E.typ_product ε ground (var fzero) 0 0 marked_sort
    (E.typ_variable (ε & ground) fzero (E.wf_extend ε ground 0 zero_sort)).
Definition source_number := Binary.quote root.
Theorem accepted : Binary.proof_check source_number = true.
Proof. apply Binary.quoted_proof_checked. Qed.
Theorem suite_in_root t : In t suite -> occurs (leaf t) (P.quote_typing root).
Proof. rewrite <- same_suite; intros [i [<- Hi]]%in_map_iff.
  apply left_child, right_child, joined; exact Hi. Qed.
Theorem decoded_root : ProofBinaryCodec.decode source_number = Some (P.quote_typing root).
Proof. apply ProofBinaryCodec.roundtrip. Qed.

Theorem formation_verdict : Binary.proof_of_bottom source_number = false.
Proof.
  unfold Binary.proof_of_bottom; rewrite decoded_root; unfold P.accepts_bottom, P.bottom_claim.
  destruct (P.typing_quotation_checked _ _ _ _ root) as [C K].
  rewrite K, C, ExplicitRuleCodes.judgment_roundtrip; reflexivity.
Qed.

(** An arbitrary putative Bottom derivation can carry precisely this same
    whole subtree without changing its original subject or classifier. *)
Definition decorate {t} (d : E.typ ε t Bot) : E.typ ε t Bot :=
  E.typ_conversion ε t Bot Bot 1 d (E.equal_reflexive ε Bot (𝓤 1) root).
Theorem decorated_verdict t (d : E.typ ε t Bot) :
  Binary.proof_of_bottom (Binary.quote (decorate d)) = true /\
  occurs (P.quote_typing root) (P.quote_typing (decorate d)).
Proof.
  split; [apply Binary.bottom_coverage|]. apply right_child.
  eapply at_child; [now left|apply at_root].
Qed.

Definition sound_below_root sort pi close run member :=
  forall t, occurs (leaf t) (P.quote_typing root) ->
     forall r, valid sort pi close run member (context t) r ->
     member (value sort pi close run r (classifier t)) (value sort pi close run r (subject t))
     /\ beta_at sort pi close run member r (subject t).

Theorem root_table_obstruction sort pi close run member bound
  (cap : forall a x, member (sort 1) a -> member a x -> x < bound)
  (local_sound : sound_below_root sort pi close run member) :
  ~ (forall x, ~member (value sort pi close run empty Bot) x).
Proof.
  eapply (no_finite_table sort pi close run member); [|exact cap].
  unfold fits_suite; intros t H; apply local_sound, suite_in_root,H.
Qed.

Corollary supplied_tower_obstruction sort pi close run member
  (local_sound : sound_below_root sort pi close run member)
  (cap : forall a x, member (sort 1) a -> member a x ->
    x <= Bounds.tower (source_number / 2) 2) :
  ~ (forall x, ~member (value sort pi close run empty Bot) x).
Proof.
  eapply root_table_obstruction with (bound := S (Bounds.tower (source_number / 2) 2));
    [intros; apply le_n_S, cap with (a := a); assumption|exact local_sound].
Qed.

Print Assumptions accepted.
Print Assumptions formation_verdict.
Print Assumptions decorated_verdict.
Print Assumptions supplied_tower_obstruction.
Print Assumptions decoded_root.
Print Assumptions suite_in_root.
Print Assumptions root_table_obstruction.
