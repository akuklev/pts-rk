From Stdlib Require Import Lists.List Arith.PeanoNat NArith.BinNat Bool.Bool.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortInjection PRAMPortSignature
  PRAMFiniteAlphabet.
From PTSrk.ExplicitPTS.research Require Import RadixPartitionRefinement RadixMinimize
  RadixQuotient.
From PTSrk.ExplicitPTS.research Require RadixRestriction.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A proposal gives one group number per source label. The numbers are
    opaque. The first occurrence supplies the representative. Only the
    finite checks below authorize installation of the image table. *)
Section Groups.
Context {L : Set} (eqL : equality L) (xs : list L).
Definition grouping (proposal : list N) :=
  let keys := index eqL (combine xs proposal) in
  classify eqL (opt_eq N.eq_dec) xs keys.

Lemma fixed (cover : forall x, In x xs) proposal x :
  grouping proposal (grouping proposal x) = grouping proposal x.
Proof. unfold grouping; apply class_eq; [exact cover|apply class_key]. Qed.
End Groups.

(** Enumerate the defined cells once. In particular [Some empty] is a
    real rule. Trying the two class representatives alone would lose
    rules when that particular pair is absent. *)
Section Cells.
Context {L : Set} (xs : list L) (pol : L -> bool)
  (T : L -> L -> option (graph@{Set Set Set Set} L nat)).
Definition cells :=
  let negatives := filter (fun n => negb (pol n)) xs in
  flat_map (fun p => flat_map (PRAMFiniteAlphabet.rows T p) negatives) (filter pol xs).

Lemma cell_spec p n g :
  In (p,n,g) cells <->
    (In p xs /\ pol p = true) /\ (In n xs /\ pol n = false) /\ T p n = Some g.
Proof.
  unfold cells; split.
  - intro H; apply in_flat_map in H as [x [P H]]; apply in_flat_map in H as [y [N H]].
    apply filter_In in P; apply filter_In in N as [M N]; apply negb_true_iff in N.
    unfold PRAMFiniteAlphabet.rows in H; destruct (T x y) eqn:E; [|contradiction].
    destruct H as [H|[]]; inversion H; subst; auto.
  - intros [P [[N B] E]]; apply in_flat_map; exists p; split; [now apply filter_In|].
    apply in_flat_map; exists n; split; [apply filter_In; now rewrite B|].
    unfold PRAMFiniteAlphabet.rows; rewrite E; now left.
Qed.
End Cells.

(** Build an index of all renamed rules. For every original entry,
    check the full graph at its new key, including all port numbers and
    bound wires. The returned function shares the checked index. *)
Section Image.
Context {L K : Set} (eqK : equality K) (i : L -> K)
  (xs : list L) (pol : L -> bool)
  (T : L -> L -> option (graph@{Set Set Set Set} L nat)).
Local Abbreviation rhs := (graph@{Set Set Set Set} K nat).
Definition relabel (r : L * L * graph@{Set Set Set Set} L nat) :=
  ((i (fst (fst r)), i (snd (fst r))), place i (snd r)).
Definition agrees (get : K * K -> option rhs) (e : K * K * rhs) :=
  match get (fst e) with
  | Some h => if graph_eq eqK Nat.eq_dec h (snd e) then true else false
  | None => false
  end.
Definition image :=
  let es := map relabel (cells xs pol T) in
  let get := index (pair_eq eqK eqK) es in
  if forallb (agrees get) es then Some (fun p n => get (p,n)) else None.

Theorem image_ok (cover : forall x, In x xs) ar B
  (W : rules_well_formed pol ar T B) U :
  image = Some U ->
  (forall p n g, T p n = Some g -> U (i p) (i n) = Some (place i g)) /\
  (forall p n h, U p n = Some h -> exists a b g,
    T a b = Some g /\ p = i a /\ n = i b /\ h = place i g).
Proof.
  unfold image; set (es := map _ _); set (get := index _ _).
  destruct (forallb _ _) eqn:A; [|discriminate].
  intro E; injection E as <-; split.
  - intros p n g H; destruct (W p n g H) as [P [N _]].
    assert (M : In (relabel (p,n,g)) es).
    { apply in_map; apply cell_spec; auto. }
    apply forallb_forall with (x:=relabel (p,n,g)) in A; [|assumption].
    unfold agrees, relabel in A; cbn [fst snd] in A.
    destruct (get _) as [h|] eqn:G; [|discriminate].
    destruct (graph_eq _ _ _ _); [now subst|discriminate].
  - intros p n h H; apply found in H; apply in_map_iff in H as [[[a b] g] [E J]].
    apply cell_spec in J as [_ [_ D]]; unfold relabel in E; cbn in E.
    injection E as X Y Z; exists a,b,g; auto.
Qed.
End Image.

Section Check.
Context {L : Set} (eqL : equality L) (xs : list L)
  (pol : L -> bool) (ar : L -> nat)
  (T : L -> L -> option (graph@{Set Set Set Set} L nat)) (public : list L)
  (f : L -> L) (I : forall x, f (f x) = f x).
Local Abbreviation code := (@encode L f I).
Local Abbreviation obs := (observe eqL pol ar public).
Definition same_interface x :=
  if pair_eq (pair_eq Bool.bool_dec Nat.eq_dec) (opt_eq eqL) (obs (f x)) (obs x)
  then true else false.
Definition check :=
  if forallb same_interface xs
  then image (@RadixRestriction.compare L eqL f) code xs pol T
  else None.

Theorem checked (cover : forall x, In x xs) B (W : rules_well_formed pol ar T B) U :
  check = Some U ->
  (forall x, pol (f x) = pol x) /\
  (forall x, ar (f x) = ar x) /\
  (forall x, In x public -> f x = x) /\
  (forall p n g, T p n = Some g -> U (code p) (code n) = Some (place code g)) /\
  rules_well_formed (@positive L f pol) (@degree L f ar) U B.
Proof.
  unfold check; destruct (forallb _ _) eqn:S; [|discriminate]; intro H.
  assert (Obs : forall x, obs (f x) = obs x).
  { intro x; apply forallb_forall with (x:=x) in S; [|apply cover].
    unfold same_interface in S; destruct (pair_eq _ _ _ _); congruence. }
  assert (P : forall x, pol (f x) = pol x) by
    (intro x; specialize (Obs x); unfold observe in Obs; congruence).
  assert (A : forall x, ar (f x) = ar x) by
    (intro x; specialize (Obs x); unfold observe in Obs; congruence).
  split; [exact P|]; split; [exact A|]; split.
  - intros x X; specialize (Obs x); unfold observe in Obs.
    destruct (in_dec eqL x public), (in_dec eqL (f x) public); congruence.
  - destruct (image_ok _ _ _ cover W H) as [D R].
    split; [exact D|].
    intros p n h K; destruct (R p n h K) as [a [b [g [M [-> [-> ->]]]]]].
    exact (@embedded L _ code pol (@positive L f pol) ar (@degree L f ar) T B
      a b g P A W M).
Qed.
End Check.
Print Assumptions checked.
