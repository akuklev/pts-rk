From Stdlib Require Import Lists.List.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace
  RAMPortInjection PRAMFiniteAlphabet.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A closed set of symbols suffices to replay every round from an input
    over that set. Nothing is required of the relabelling outside it. *)
Section Support.
Context {S : Set} (keep : S -> Prop).
Definition supported {A : Set} (t : term S A) := Forall keep (term_symbols t).
Definition contained {A : Set} (g : graph S A) := Forall keep (graph_symbols g).

Lemma children {A : Set} (xs : list (term S A)) :
  Forall keep (flat_map term_symbols xs) <-> Forall supported xs.
Proof.
  induction xs; cbn [flat_map]; [split; constructor|].
  rewrite Forall_app, IHxs, Forall_cons_iff. reflexivity.
Qed.

Lemma plug_term {A B : Set} (f : A -> term S B) t :
  supported (sub_term f t) <-> supported t /\ Forall (fun a => supported (f a)) (names t).
Proof.
  induction t using terms; unfold supported in *; cbn [sub_term term_symbols names].
  - rewrite Forall_cons_iff. intuition constructor.
  - rewrite !Forall_cons_iff. induction H; cbn [map flat_map].
    + intuition constructor.
    + rewrite !Forall_app. tauto.
Qed.

Lemma lift_term {A : Set} (t : term S A) : supported (raise t) <-> supported t.
Proof.
  unfold raise; rewrite plug_term. split; [tauto|].
  intro H; split; [assumption|]. apply Forall_forall; intros; constructor.
Qed.

Lemma lift_args {A B : Set} (f : A -> term S B) xs :
  Forall (fun a => supported (up f a)) xs <->
  Forall (fun a => supported (f a)) (unbind xs).
Proof.
  induction xs as [|[a|] xs IH]; cbn [unbind flat_map List.app up]; [split; constructor| |].
  - rewrite !Forall_cons_iff. cbn [up]. rewrite lift_term, IH; reflexivity.
  - rewrite Forall_cons_iff, IH; split; [tauto|intro; split; [constructor|assumption]].
Qed.

Lemma equation_ok {A : Set} (x y : term S A) :
  contained (equation x y) <-> supported x /\ supported y.
Proof. unfold contained; cbn [graph_symbols]; apply Forall_app. Qed.

Lemma beside_ok {A : Set} (g h : graph S A) :
  contained (beside g h) <-> contained g /\ contained h.
Proof. unfold contained; cbn [graph_symbols]; apply Forall_app. Qed.

Lemma node_ok {A : Set} s (xs : list (term S A)) :
  supported (node s xs) <-> keep s /\ Forall supported xs.
Proof.
  unfold supported at 1; cbn [term_symbols]. rewrite Forall_cons_iff, children. reflexivity.
Qed.

Lemma plug_graph {A B : Set} (f : A -> term S B) g :
  contained (sub_graph f g) <-> contained g /\ Forall (fun a => supported (f a)) (free_names g).
Proof.
  revert B f; induction g; intros B f; cbn [sub_graph free_names].
  - split; [intro; split; constructor|intro; constructor].
  - rewrite !equation_ok, Forall_app, !plug_term; tauto.
  - rewrite !beside_ok, Forall_app, IHg1, IHg2; tauto.
  - unfold contained in *; cbn [graph_symbols].
    rewrite IHg, lift_args; reflexivity.
Qed.

Lemma lower_args {A : Set} (t : term S A) xs :
  occurrences xs = 1 ->
  (Forall (fun a => supported (lower t a)) xs <-> supported t).
Proof.
  intro H; split.
  - rewrite Forall_forall. intro Q; apply (Q None).
    clear Q. induction xs as [|[a|] xs IH]; cbn in *; [discriminate|right; auto|now left].
  - intro K; apply Forall_forall. intros [a|] _; [constructor|assumption].
Qed.

(** The occurrence premise in [forward] also justifies the reverse
    direction. Every symbol of the substituted term is still present. *)
Lemma equivalent_support {A : Set} (g h : graph S A) :
  equivalent g h -> (contained g <-> contained h).
Proof.
  induction 1; try tauto.
  - rewrite !beside_ok; tauto.
  - rewrite !equation_ok; tauto.
  - change (contained (beside (equation (var None) (raise t)) g) <-> contained (sub_graph (lower t) g)).
    rewrite beside_ok, equation_ok, lift_term, plug_graph, lower_args by assumption.
    assert (supported (@var S (option A) None)) by constructor. tauto.
Qed.
End Support.

Section Replay.
Context {S T : Set} (keep : S -> Prop) (i : S -> T)
  (ps : S -> bool) (pt : T -> bool)
  (st : S -> S -> option (graph@{Set Set Set Set} S nat))
  (tt : T -> T -> option (graph@{Set Set Set Set} T nat)).
Hypotheses
  (closed : forall p n g, keep p -> keep n -> st p n = Some g ->
    forall x, In x (graph_symbols g) -> keep x)
  (polar : forall s, keep s -> pt (i s) = ps s)
  (rules : forall p n, keep p -> keep n ->
    tt (i p) (i n) = option_map (place i) (st p n)).

Lemma load_supported {A : Set} (x : term S A) xs :
  supported keep x -> Forall (supported keep) xs ->
  forall j, supported keep (load x xs j).
Proof.
  intros X L. unfold load. induction L; intros [|j]; cbn; auto.
Qed.

Lemma contract {A : Set} (x : term S A) xs p n h :
  keep p -> keep n -> supported keep x -> Forall (supported keep) xs ->
  option_map (sub_graph (load x xs)) (st p n) = Some h -> contained keep h.
Proof.
  intros P N X Args. destruct (st p n) as [g|] eqn:E; [|discriminate].
  intro H; injection H as <-. apply plug_graph. split.
  - apply Forall_forall, (closed P N E).
  - apply Forall_forall; intros; now apply load_supported.
Qed.

Lemma encounter_support {A : Set} (x y : term S A) h :
  supported keep x -> supported keep y ->
  encounter ps st x y = Some h -> contained keep h.
Proof.
  destruct x as [|p xs], y as [|n ys]; try discriminate.
  intros X Y; pose proof X as F.
  apply node_ok in X as [P L]; apply node_ok in Y as [N R].
  cbn [encounter]. destruct (ps p), (ps n); try discriminate;
    apply contract; auto; apply Forall_app; auto.
Qed.

Lemma meeting {A : Set} (x y : term S A) :
  supported keep x -> supported keep y ->
  encounter pt tt (rename i x) (rename i y) = option_map (place i) (encounter ps st x y).
Proof.
  destruct x as [|p xs], y as [|n ys]; try reflexivity.
  rewrite !node_ok. intros [P _] [N _].
  cbn [rename encounter]; rewrite (polar P), (polar N).
  destruct (ps p), (ps n); try reflexivity;
    rewrite rules, <-map_app by assumption; destruct (st _ _);
    cbn [option_map]; auto; f_equal; apply (host_load i (node p xs)).
Qed.

Lemma replay_scan {A : Set} (g h : graph S A) w :
  scan ps st g w h -> contained keep g ->
  contained keep h /\ scan pt tt (place i g) w (place i h).
Proof.
  induction 1; intro G; cbn [place].
  - split; [assumption|constructor].
  - split; [assumption|]. apply equation_ok in G as [X Y].
    apply skip. rewrite (meeting X Y), H; reflexivity.
  - apply equation_ok in G as [X Y]. split.
    + exact (encounter_support X Y H).
    + apply interact. rewrite (meeting X Y), H; reflexivity.
  - apply beside_ok in G as [L R].
    destruct (IHscan1 L) as [U M], (IHscan2 R) as [V N].
    split; [apply beside_ok; auto|now apply independent].
  - destruct (IHscan G) as [K R]. split; [exact K|now apply inside].
Qed.

Lemma replay_round {A : Set} (g h : graph S A) w :
  round ps st g w h -> contained keep g ->
  contained keep h /\ round pt tt (place i g) w (place i h).
Proof.
  intros [g0 u v h0 w0 B U R E] G.
  apply (equivalent_support keep B) in G.
  destruct (replay_scan R G) as [V M].
  split; [apply (equivalent_support keep E), V|].
  eapply sweep; [apply equivalence, B|apply visible, U|exact M|apply equivalence, E].
Qed.

Theorem path {A : Set} (g h : graph S A) d w :
  (forall x, In x (graph_symbols g) -> keep x) ->
  RAMPortTrace.path ps st g d w h ->
  RAMPortTrace.path pt tt (place i g) d w (place i h).
Proof.
  intros G Run; apply Forall_forall in G.
  induction Run; [constructor|].
  destruct (replay_round H G) as [K M].
  eapply RAMPortTrace.step; [exact M|now apply IHRun].
Qed.
End Replay.

Print Assumptions path.
