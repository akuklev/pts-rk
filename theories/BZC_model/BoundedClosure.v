(** Least closure of positive, bounded rules inside a supplied set of judgments.
    The evolving relation is not available to guards or quantifier bounds.
    Consequently positivity is enforced by syntax, rather than assumed.

    All separation predicates below have explicit Bounded.Formula certificates.
    The Ens proofs check their meaning; [candidate_exists_in_BZC] is additionally
    an actual instance of the material BZC deduction system. This module does
    not yet encode [Denotation.denotes] or translate model soundness into BZC. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import BoundedFormulas BoundedFormulaTransport
  MaterialSetTheory MaterialZermelo.

Module BoundedClosure.
Import Bounded.

Inductive Rule : nat -> Type :=
| guard {n} (p : Formula n) : Rule n
| recursive {n} (j : Fin n) : Rule n
| both {n} (p q : Rule n) : Rule n
| either {n} (p q : Rule n) : Rule n
| given {n} (p : Formula n) (q : Rule n) : Rule n
| every {n} (bound : Fin n) (body : Rule (S n)) : Rule n
| some {n} (bound : Fin n) (body : Rule (S n)) : Rule n.

Fixpoint rule_holds {n} (p : Rule n) : (Fin n -> Ens) -> Ens -> Prop :=
  match p with
  | @guard _ p => fun r R => holds p r
  | @recursive _ j => fun r R => IN (r j) R
  | @both _ p q => fun r R => rule_holds p r R /\ rule_holds q r R
  | @either _ p q => fun r R => rule_holds p r R \/ rule_holds q r R
  | @given _ p q => fun r R => holds p r -> rule_holds q r R
  | @every _ b p => fun r R => forall x, IN x (r b) -> rule_holds p (fin_match x r) R
  | @some _ b p => fun r R => exists x, IN x (r b) /\ rule_holds p (fin_match x r) R
  end.

Lemma rule_extensional {n} (p : Rule n) :
  forall r r' R R', (forall i, EQ (r i) (r' i)) -> EQ R R' ->
  (rule_holds p r R <-> rule_holds p r' R').
Proof.
  induction p; intros r r' R R' E ER; cbn [rule_holds].
  - apply holds_extensional; exact E.
  - split; intro H.
    + eapply IN_sound_right; [exact ER |].
      eapply IN_sound_left; [apply E | exact H].
    + eapply IN_sound_right; [apply EQ_sym; exact ER |].
      eapply IN_sound_left; [apply EQ_sym, E | exact H].
  - rewrite (IHp1 r r' R R' E ER), (IHp2 r r' R R' E ER); reflexivity.
  - rewrite (IHp1 r r' R R' E ER), (IHp2 r r' R R' E ER); reflexivity.
  - rewrite (holds_extensional p r r' E), (IHp r r' R R' E ER); reflexivity.
  - split; intros H x Hx.
    + apply (proj1 (IHp _ _ R R' (formula_environment_extend x r r' E) ER)).
      apply H. eapply IN_sound_right; [apply EQ_sym, E | exact Hx].
    + apply (proj2 (IHp _ _ R R' (formula_environment_extend x r r' E) ER)).
      apply H. eapply IN_sound_right; [apply E | exact Hx].
  - split; intros [x [Hx HP]]; exists x; split.
    + eapply IN_sound_right; [apply E | exact Hx].
    + apply (proj1 (IHp _ _ R R' (formula_environment_extend x r r' E) ER)); exact HP.
    + eapply IN_sound_right; [apply EQ_sym, E | exact Hx].
    + apply (proj2 (IHp _ _ R R' (formula_environment_extend x r r' E) ER)); exact HP.
Qed.

Theorem rule_monotone {n} (p : Rule n) :
  forall r R R', INC R R' -> rule_holds p r R -> rule_holds p r R'.
Proof.
  induction p; intros r R R' E H; cbn [rule_holds] in *.
  - exact H.
  - apply E; exact H.
  - split; [eapply IHp1 | eapply IHp2]; eauto; tauto.
  - destruct H as [H|H]; [left; eapply IHp1 | right; eapply IHp2]; eauto.
  - intro HP; eapply IHp; [exact E | apply H; exact HP].
  - intros x Hx; eapply IHp; [exact E | apply H; exact Hx].
  - destruct H as [x [Hx HP]]; exists x; split; [exact Hx |].
    eapply IHp; eauto.
Qed.

Fixpoint rule_formula {n m} (p : Rule n) (f : Fin n -> Fin m)
  (relation : Fin m) : Formula m :=
  match p in Rule k return (Fin k -> Fin m) -> Formula m with
  | @guard _ p => fun f => rename_formula f p
  | @recursive _ j => fun f => member (f j) relation
  | @both _ p q => fun f => conj (rule_formula p f relation) (rule_formula q f relation)
  | @either _ p q => fun f => disj (rule_formula p f relation) (rule_formula q f relation)
  | @given _ p q => fun f => impl (rename_formula f p) (rule_formula q f relation)
  | @every _ b p => fun f => all (f b) (rule_formula p (weak f) (fsucc relation))
  | @some _ b p => fun f => ex (f b) (rule_formula p (weak f) (fsucc relation))
  end f.

Theorem rule_formula_correct {n} (p : Rule n) :
  forall m (f : Fin n -> Fin m) relation r,
  holds (rule_formula p f relation) r <->
  rule_holds p (fun i => r (f i)) (r relation).
Proof.
  induction p; intros m f relation r; cbn [rule_formula holds rule_holds].
  - apply holds_rename.
  - reflexivity.
  - rewrite IHp1, IHp2; reflexivity.
  - rewrite IHp1, IHp2; reflexivity.
  - rewrite holds_rename, IHp; reflexivity.
  - assert (E : forall x,
        holds (rule_formula p (weak f) (fsucc relation)) (fin_match x r) <->
        rule_holds p (fin_match x (fun i => r (f i))) (r relation)).
    { intro x; rewrite IHp. apply rule_extensional; [|apply EQ_refl].
      intro i; dependent elimination i; apply EQ_refl. }
    setoid_rewrite E; reflexivity.
  - assert (E : forall x,
        holds (rule_formula p (weak f) (fsucc relation)) (fin_match x r) <->
        rule_holds p (fin_match x (fun i => r (f i))) (r relation)).
    { intro x; rewrite IHp. apply rule_extensional; [|apply EQ_refl].
      intro i; dependent elimination i; apply EQ_refl. }
    setoid_rewrite E; reflexivity.
Qed.

Definition step {n} (p : Rule (S n)) (r : Fin n -> Ens) (R j : Ens) :=
  rule_holds p (fin_match j r) R.
Definition closed {n} J (p : Rule (S n)) r R :=
  forall j, IN j J -> step p r R j -> IN j R.

Definition closed_formula {n m} (p : Rule (S n))
  (params : Fin n -> Fin m) (J R : Fin m) : Formula m :=
  all J (impl (rule_formula p (weak params) (fsucc R))
    (member fzero (fsucc R))).

Lemma closed_formula_correct {n m} (p : Rule (S n)) params J R r :
  holds (@closed_formula n m p params J R) r <->
  closed (r J) p (fun i => r (params i)) (r R).
Proof.
  unfold closed_formula, closed, step; cbn [holds].
  assert (E : forall j,
      holds (rule_formula p (weak params) (fsucc R)) (fin_match j r) <->
      rule_holds p (fin_match j (fun i => r (params i))) (r R)).
  { intro j; rewrite rule_formula_correct.
    apply rule_extensional; [|apply EQ_refl].
    intro i; dependent elimination i; apply EQ_refl. }
  setoid_rewrite E; reflexivity.
Qed.

(** Free variables: candidate judgment, J, Power J, fixed parameters.
    The quantified R ranges over Power J, never over the whole universe. *)
Definition least_formula {n} (p : Rule (S n)) : Formula (S (S (S n))) :=
  all (fsucc (fsucc fzero))
    (impl (closed_formula p
      (fun i => fsucc (fsucc (fsucc (fsucc i))))
      (fsucc (fsucc fzero)) fzero)
      (member (fsucc fzero) fzero)).

Lemma least_formula_correct {n} (p : Rule (S n)) r j J Q :
  holds (least_formula p) (fin_match j (fin_match J (fin_match Q r))) <->
  forall R, IN R Q -> closed J p r R -> IN j R.
Proof.
  unfold least_formula; cbn [holds].
  setoid_rewrite closed_formula_correct.
  cbn [fin_match]; reflexivity.
Qed.

Definition least {n} J (p : Rule (S n)) r :=
  Comp J (fun j => holds (least_formula p)
    (fin_match j (fin_match J (fin_match (Power J) r)))).

Lemma least_predicate_extensional {n} J (p : Rule (S n)) r :
  forall x y,
  holds (least_formula p) (fin_match x (fin_match J (fin_match (Power J) r))) ->
  EQ x y ->
  holds (least_formula p) (fin_match y (fin_match J (fin_match (Power J) r))).
Proof.
  intros x y H E.
  assert (ER : forall i,
    EQ (fin_match x (fin_match J (fin_match (Power J) r)) i)
       (fin_match y (fin_match J (fin_match (Power J) r)) i)).
  { intro i; dependent elimination i; cbn; [exact E | apply EQ_refl]. }
  exact (proj1 (holds_extensional (least_formula p) _ _ ER) H).
Qed.

Theorem least_spec {n} J (p : Rule (S n)) r j :
  IN j (least J p r) <->
  IN j J /\ forall R, IN R (Power J) -> closed J p r R -> IN j R.
Proof.
  split; intro H.
  - split; [exact (Comp_INC _ _ _ H) |].
    apply (proj1 (least_formula_correct p r j J (Power J))).
    exact (IN_Comp_P _ _ _ (least_predicate_extensional J p r) H).
  - destruct H as [HJ HR]. apply IN_P_Comp.
    + apply least_predicate_extensional.
    + exact HJ.
    + apply (proj2 (least_formula_correct p r j J (Power J))); exact HR.
Qed.

Theorem least_bound {n} J (p : Rule (S n)) r : INC (least J p r) J.
Proof. apply Comp_INC. Qed.

Theorem least_minimal {n} J (p : Rule (S n)) r R :
  INC R J -> closed J p r R -> INC (least J p r) R.
Proof.
  intros RJ HR j Hj; apply least_spec in Hj.
  apply (proj2 Hj R); [apply INC_IN_Power; exact RJ | exact HR].
Qed.

Theorem least_closed {n} J (p : Rule (S n)) r : closed J p r (least J p r).
Proof.
  intros j HJ Hj. apply least_spec; split; [exact HJ |].
  intros R HR HC; apply HC; [exact HJ |].
  eapply rule_monotone; [|exact Hj].
  apply least_minimal; [apply IN_Power_INC; exact HR | exact HC].
Qed.

(** The one-step operator also has a bounded formula certificate. *)
Definition step_formula {n} (p : Rule (S n)) : Formula (S (S n)) :=
  rule_formula p (weak (@fsucc n)) (fsucc fzero).

Lemma step_formula_correct {n} (p : Rule (S n)) r R j :
  holds (step_formula p) (fin_match j (fin_match R r)) <-> step p r R j.
Proof.
  unfold step_formula, step; rewrite rule_formula_correct.
  apply rule_extensional; [|apply EQ_refl].
  intro i; dependent elimination i; apply EQ_refl.
Qed.

Definition advance {n} J (p : Rule (S n)) r R :=
  Comp J (fun j => holds (step_formula p) (fin_match j (fin_match R r))).

Lemma step_predicate_extensional {n} (p : Rule (S n)) r R :
  forall x y, holds (step_formula p) (fin_match x (fin_match R r)) -> EQ x y ->
  holds (step_formula p) (fin_match y (fin_match R r)).
Proof.
  intros x y H E.
  assert (ER : forall i,
    EQ (fin_match x (fin_match R r) i) (fin_match y (fin_match R r) i)).
  { intro i; dependent elimination i; cbn; [exact E | apply EQ_refl]. }
  exact (proj1 (holds_extensional (step_formula p) _ _ ER) H).
Qed.

Lemma advance_spec {n} J (p : Rule (S n)) r R j :
  IN j (advance J p r R) <-> IN j J /\ step p r R j.
Proof.
  split; intro H.
  - split; [exact (Comp_INC _ _ _ H) |]. apply step_formula_correct.
    exact (IN_Comp_P _ _ _ (step_predicate_extensional p r R) H).
  - destruct H as [HJ HP]; apply IN_P_Comp.
    + apply step_predicate_extensional.
    + exact HJ.
    + apply step_formula_correct; exact HP.
Qed.

Theorem least_fixed_point {n} J (p : Rule (S n)) r :
  EQ (least J p r) (advance J p r (least J p r)).
Proof.
  assert (AD : INC (advance J p r (least J p r)) (least J p r)).
  { intros j Hj; apply advance_spec in Hj; destruct Hj as [HJ HP].
    exact (least_closed J p r j HJ HP). }
  apply INC_EQ; [apply least_minimal | exact AD].
  - apply Comp_INC.
  - intros j HJ HP; apply advance_spec; split; [exact HJ |].
    eapply rule_monotone; [exact AD | exact HP].
Qed.

(** This proof uses the deduction constructors, not the fact that Ens happens
    to satisfy arbitrary separation. Q is a supplied parameter here; in the
    least-closure construction it is Power J, supplied by the powerset axiom.
    Internal derivations of the closure/fixed-point properties are separate
    from this existence instance and from the Ens proofs above. *)
Theorem candidate_exists_in_BZC {n} (p : Rule (S n)) :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC
    (S (S n)) nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation fzero (least_formula p)).
Proof.
  apply MaterialSetTheory.MaterialSetTheory.d_axiom.
  apply MaterialZermelo.MaterialZermelo.bzc_zermelo.
  apply MaterialZermelo.MaterialZermelo.bz_separation.
Qed.

(** A model-independent check of the foundation requirements. In this
    section equality is ordinary equality in an arbitrary first-order
    domain. The only set-existence premises are the powerset axiom and
    Separation for the existing syntactically bounded language. Neither
    Ens, general comprehension, Replacement, Choice, GCH nor a hierarchy
    appears in the theorem. This is a semantic consequence of those two
    axiom schemas, not a [derives] proof of model soundness. *)
Section ArbitraryMembership.
Context {M : Type} (mem : M -> M -> Prop).

Fixpoint interprets {n} (p : Formula n) : (Fin n -> M) -> Prop :=
  match p with
  | @equal _ x y => fun r => r x = r y
  | @member _ x y => fun r => mem (r x) (r y)
  | @falsum _ => fun _ => False
  | @conj _ p q => fun r => interprets p r /\ interprets q r
  | @disj _ p q => fun r => interprets p r \/ interprets q r
  | @impl _ p q => fun r => interprets p r -> interprets q r
  | @all _ b p => fun r => forall x, mem x (r b) -> interprets p (fin_match x r)
  | @ex _ b p => fun r => exists x, mem x (r b) /\ interprets p (fin_match x r)
  end.

Lemma environment_agrees {n} x (r r' : Fin n -> M) :
  (forall i, r i = r' i) -> forall i, fin_match x r i = fin_match x r' i.
Proof. intros E i; dependent elimination i; cbn; [reflexivity | apply E]. Qed.

Lemma interprets_extensional {n} (p : Formula n) :
  forall r r', (forall i, r i = r' i) -> (interprets p r <-> interprets p r').
Proof.
  induction p; intros r r' E; cbn [interprets].
  - rewrite (E x), (E y); reflexivity.
  - rewrite (E x), (E y); reflexivity.
  - reflexivity.
  - rewrite (IHp1 r r' E), (IHp2 r r' E); reflexivity.
  - rewrite (IHp1 r r' E), (IHp2 r r' E); reflexivity.
  - rewrite (IHp1 r r' E), (IHp2 r r' E); reflexivity.
  - rewrite (E bound). setoid_rewrite (fun x => IHp _ _ (environment_agrees x r r' E)).
    reflexivity.
  - rewrite (E bound). setoid_rewrite (fun x => IHp _ _ (environment_agrees x r r' E)).
    reflexivity.
Qed.

Lemma interprets_rename {n} (p : Formula n) :
  forall m (f : Fin n -> Fin m) r,
  interprets (rename_formula f p) r <-> interprets p (fun i => r (f i)).
Proof.
  induction p; intros m f r; cbn [rename_formula interprets]; try reflexivity.
  - rewrite IHp1, IHp2; reflexivity.
  - rewrite IHp1, IHp2; reflexivity.
  - rewrite IHp1, IHp2; reflexivity.
  - assert (E : forall x, interprets (rename_formula (weak f) p) (fin_match x r) <->
        interprets p (fin_match x (fun i => r (f i)))).
    { intro x; rewrite IHp; apply interprets_extensional.
      intro i; dependent elimination i; reflexivity. }
    setoid_rewrite E; reflexivity.
  - assert (E : forall x, interprets (rename_formula (weak f) p) (fin_match x r) <->
        interprets p (fin_match x (fun i => r (f i)))).
    { intro x; rewrite IHp; apply interprets_extensional.
      intro i; dependent elimination i; reflexivity. }
    setoid_rewrite E; reflexivity.
Qed.

Fixpoint rule_in {n} (p : Rule n) : (Fin n -> M) -> (M -> Prop) -> Prop :=
  match p with
  | @guard _ p => fun r R => interprets p r
  | @recursive _ j => fun r R => R (r j)
  | @both _ p q => fun r R => rule_in p r R /\ rule_in q r R
  | @either _ p q => fun r R => rule_in p r R \/ rule_in q r R
  | @given _ p q => fun r R => interprets p r -> rule_in q r R
  | @every _ b p => fun r R => forall x, mem x (r b) -> rule_in p (fin_match x r) R
  | @some _ b p => fun r R => exists x, mem x (r b) /\ rule_in p (fin_match x r) R
  end.

Lemma rule_in_extensional {n} (p : Rule n) :
  forall r r' R, (forall i, r i = r' i) -> (rule_in p r R <-> rule_in p r' R).
Proof.
  induction p; intros r r' R E; cbn [rule_in].
  - apply interprets_extensional; exact E.
  - rewrite E; reflexivity.
  - rewrite (IHp1 r r' R E), (IHp2 r r' R E); reflexivity.
  - rewrite (IHp1 r r' R E), (IHp2 r r' R E); reflexivity.
  - rewrite (interprets_extensional p r r' E), (IHp r r' R E); reflexivity.
  - rewrite (E bound). setoid_rewrite (fun x => IHp _ _ R (environment_agrees x r r' E)).
    reflexivity.
  - rewrite (E bound). setoid_rewrite (fun x => IHp _ _ R (environment_agrees x r r' E)).
    reflexivity.
Qed.

Lemma rule_in_monotone {n} (p : Rule n) :
  forall r R R', (forall j, R j -> R' j) -> rule_in p r R -> rule_in p r R'.
Proof.
  induction p; intros r R R' E HP; cbn [rule_in] in *.
  - exact HP.
  - apply E; exact HP.
  - split; [eapply IHp1 | eapply IHp2]; eauto; tauto.
  - destruct HP as [HP|HP]; [left; eapply IHp1 | right; eapply IHp2]; eauto.
  - intro H; eapply IHp; [exact E | apply HP; exact H].
  - intros x Hx; eapply IHp; [exact E | apply HP; exact Hx].
  - destruct HP as [x [Hx HP]]; exists x; split; [exact Hx |].
    eapply IHp; eauto.
Qed.

Lemma rule_formula_in {n} (p : Rule n) :
  forall m (f : Fin n -> Fin m) relation r,
  interprets (rule_formula p f relation) r <->
  rule_in p (fun i => r (f i)) (fun j => mem j (r relation)).
Proof.
  induction p; intros m f relation r; cbn [rule_formula interprets rule_in].
  - apply interprets_rename.
  - reflexivity.
  - rewrite IHp1, IHp2; reflexivity.
  - rewrite IHp1, IHp2; reflexivity.
  - rewrite interprets_rename, IHp; reflexivity.
  - assert (E : forall x,
        interprets (rule_formula p (weak f) (fsucc relation)) (fin_match x r) <->
        rule_in p (fin_match x (fun i => r (f i))) (fun j => mem j (r relation))).
    { intro x; rewrite IHp; apply rule_in_extensional.
      intro i; dependent elimination i; reflexivity. }
    setoid_rewrite E; reflexivity.
  - assert (E : forall x,
        interprets (rule_formula p (weak f) (fsucc relation)) (fin_match x r) <->
        rule_in p (fin_match x (fun i => r (f i))) (fun j => mem j (r relation))).
    { intro x; rewrite IHp; apply rule_in_extensional.
      intro i; dependent elimination i; reflexivity. }
    setoid_rewrite E; reflexivity.
Qed.

Definition subset_in (A B : M) := forall j, mem j A -> mem j B.
Definition step_in {n} (p : Rule (S n)) r (R j : M) :=
  rule_in p (fin_match j r) (fun k => mem k R).
Definition closed_in {n} J (p : Rule (S n)) r R :=
  forall j, mem j J -> step_in p r R j -> mem j R.

Lemma closed_formula_in {n m} (p : Rule (S n)) params J R r :
  interprets (@closed_formula n m p params J R) r <->
  closed_in (r J) p (fun i => r (params i)) (r R).
Proof.
  unfold closed_formula, closed_in, step_in; cbn [interprets].
  assert (E : forall j,
      interprets (rule_formula p (weak params) (fsucc R)) (fin_match j r) <->
      rule_in p (fin_match j (fun i => r (params i))) (fun k => mem k (r R))).
  { intro j; rewrite rule_formula_in; apply rule_in_extensional.
    intro i; dependent elimination i; reflexivity. }
  setoid_rewrite E; reflexivity.
Qed.

Lemma least_formula_in {n} (p : Rule (S n)) r j J Q :
  interprets (least_formula p) (fin_match j (fin_match J (fin_match Q r))) <->
  forall R, mem R Q -> closed_in J p r R -> mem j R.
Proof.
  unfold least_formula; cbn [interprets].
  setoid_rewrite closed_formula_in; cbn [fin_match]; reflexivity.
Qed.

Lemma step_formula_in {n} (p : Rule (S n)) r R j :
  interprets (step_formula p) (fin_match j (fin_match R r)) <-> step_in p r R j.
Proof.
  unfold step_formula, step_in; rewrite rule_formula_in; apply rule_in_extensional.
  intro i; dependent elimination i; reflexivity.
Qed.

(** These are foundation axioms, not assumptions of denotation or soundness.
    In particular [separation_in] cannot be instantiated with a native Prop
    predicate: it requires a formula of the bounded syntax. *)
Hypothesis powerset_in : forall J : M,
  exists Q, forall R, mem R Q <-> subset_in R J.
Hypothesis separation_in : forall n (q : Formula (S n)) (r : Fin n -> M) A,
  exists D, forall j, mem j D <-> mem j A /\ interprets q (fin_match j r).

Theorem least_closure_from_bounded_separation_and_power {n} J (p : Rule (S n)) r :
  exists D,
    subset_in D J /\ closed_in J p r D /\
    (forall R, subset_in R J -> closed_in J p r R -> subset_in D R) /\
    (forall j, mem j D <-> mem j J /\ step_in p r D j).
Proof.
  destruct (powerset_in J) as [Q HQ].
  destruct (separation_in _ (least_formula p) (fin_match J (fin_match Q r)) J)
    as [D HD].
  assert (DS : forall j, mem j D <-> mem j J /\
    forall R, subset_in R J -> closed_in J p r R -> mem j R).
  { intro j; rewrite HD, least_formula_in. split; intros [HJ H]; split; [exact HJ | | exact HJ |].
    - intros R HR; apply H, (proj2 (HQ R)); exact HR.
    - intros R HR; apply H, (proj1 (HQ R)); exact HR. }
  assert (DJ : subset_in D J).
  { intros j Hj; exact (proj1 (proj1 (DS j) Hj)). }
  assert (DM : forall R, subset_in R J -> closed_in J p r R -> subset_in D R).
  { intros R HR HC j Hj; exact (proj2 (proj1 (DS j) Hj) R HR HC). }
  assert (DC : closed_in J p r D).
  { intros j HJ HP; apply (proj2 (DS j)); split; [exact HJ |].
    intros R HR HC; apply HC; [exact HJ |].
    eapply rule_in_monotone; [apply DM; assumption | exact HP]. }
  destruct (separation_in _ (step_formula p) (fin_match D r) J) as [F HF].
  assert (FS : forall j, mem j F <-> mem j J /\ step_in p r D j).
  { intro j; rewrite HF, step_formula_in; reflexivity. }
  assert (FD : subset_in F D).
  { intros j Hj; apply FS in Hj; destruct Hj as [HJ HP]; exact (DC j HJ HP). }
  assert (FC : closed_in J p r F).
  { intros j HJ HP; apply (proj2 (FS j)); split; [exact HJ |].
    eapply rule_in_monotone; [exact FD | exact HP]. }
  assert (DF : subset_in D F).
  { apply DM; [|exact FC]. intros j Hj; exact (proj1 (proj1 (FS j) Hj)). }
  exists D; split; [exact DJ |]. split; [exact DC |]. split; [exact DM |].
  intros j; split.
  - intro Hj; exact (proj1 (FS j) (DF j Hj)).
  - intro HP; exact (FD j (proj2 (FS j) HP)).
Qed.

(** Bounded induction for any least closed D obtained above. The induction
    predicate also needs an actual bounded-formula certificate. *)
Theorem bounded_closure_induction {n m} J (p : Rule (S n)) r D
  (DJ : subset_in D J) (DC : closed_in J p r D)
  (DM : forall R, subset_in R J -> closed_in J p r R -> subset_in D R)
  (q : Formula (S m)) (e : Fin m -> M) :
  (forall R, subset_in R D ->
    (forall k, mem k R -> interprets q (fin_match k e)) ->
    forall j, mem j J -> step_in p r R j -> interprets q (fin_match j e)) ->
  forall j, mem j D -> interprets q (fin_match j e).
Proof.
  intro IH. destruct (separation_in _ q e D) as [C HC].
  assert (CD : subset_in C D).
  { intros j Hj; exact (proj1 (proj1 (HC j) Hj)). }
  assert (CQ : forall j, mem j C -> interprets q (fin_match j e)).
  { intros j Hj; exact (proj2 (proj1 (HC j) Hj)). }
  assert (CC : closed_in J p r C).
  { intros j HJ HP; apply (proj2 (HC j)); split.
    - apply DC; [exact HJ |]. eapply rule_in_monotone; [exact CD | exact HP].
    - exact (IH C CD CQ j HJ HP). }
  assert (DC' : subset_in D C).
  { apply DM; [|exact CC]. intros j Hj; apply DJ, CD; exact Hj. }
  intros j Hj; apply CQ, DC'; exact Hj.
Qed.
End ArbitraryMembership.

Print Assumptions rule_monotone.
Print Assumptions rule_formula_correct.
Print Assumptions least_spec.
Print Assumptions least_bound.
Print Assumptions least_minimal.
Print Assumptions least_closed.
Print Assumptions least_fixed_point.
Print Assumptions candidate_exists_in_BZC.
Print Assumptions least_closure_from_bounded_separation_and_power.
Print Assumptions bounded_closure_induction.
End BoundedClosure.
