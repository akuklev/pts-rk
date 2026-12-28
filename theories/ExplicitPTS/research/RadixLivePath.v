From Stdlib Require Import Lists.List Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A principal pair with opposite polarities but no rule would remain
    stuck. We rule it out by propagating a wire colouring backwards from
    the single answer. The argument applies even to a rejected input. *)
Section Colours.
Context {S : Set} (pos : S -> bool) (table : S -> S -> option (graph@{Set Set Set Set} S nat)).

(** A colour on a wire records a possible interaction or one endpoint
    with no partner yet. Auxiliary endpoints are unconstrained. *)
Definition colour := { uv : S * S | fst uv = snd uv \/ exists g, table (fst uv) (snd uv) = Some g }.
Definition single (s : S) : colour := exist _ (s, s) (or_introl eq_refl).
Definition join p n g (E : table p n = Some g) : colour :=
  exist _ (p, n) (or_intror (ex_intro _ g E)).
Definition agrees {A : Set} (rho : A -> colour) (t : term S A) (c : colour) :=
  match t with
  | var x => rho x = c
  | node s _ => (if pos s then fst (proj1_sig c) else snd (proj1_sig c)) = s
  end.
Definition extend {A : Set} (rho : A -> colour) (d : colour) (x : option A) :=
  match x with Some a => rho a | None => d end.
Fixpoint live {A : Set} (g : graph S A) : (A -> colour) -> Prop :=
  match g in graph _ X return (X -> colour) -> Prop with
  | empty => fun _ => True
  | equation x y => fun rho => exists c, agrees rho x c /\ agrees rho y c
  | beside x y => fun rho => live x rho /\ live y rho
  | fresh h => fun rho => exists d, live h (extend rho d)
  end.

Lemma raised {A : Set} (rho : A -> colour) t c d : agrees (extend rho d) (raise t) c <-> agrees rho t c.
Proof. destruct t; reflexivity. Qed.

(** When one occurrence is forwarded we may recover one colour for it.
    If no occurrence is used, every allowed colour works. *)
Section Forward.
Variable R : colour -> Prop.
Definition choice (n : nat) (P : colour -> Prop) :=
  (forall c, R c -> P c) \/ (0 < n /\ exists c, R c /\ P c).
Lemma weaken n P Q : choice n P -> (forall c, P c -> Q c) -> choice n Q.
Proof.
  intros [U | [N [c [K X]]]] F; [left; auto | right; split; [assumption | exists c; auto]].
Qed.
Lemma combine n m P Q : n + m <= 1 -> choice n P -> choice m Q ->
  choice (n + m) (fun c => P c /\ Q c).
Proof.
  intros B [U | [N [c [K X]]]] [V | [M [d [L Y]]]].
  - left; auto.
  - right; split; [lia | exists d; auto].
  - right; split; [lia | exists c; auto].
  - lia.
Qed.
Definition weight {A : Set} (k : A -> bool) l := length (filter k l).
Lemma cat {A : Set} (k : A -> bool) a b : weight k (a ++ b) = weight k a + weight k b.
Proof. unfold weight; now rewrite filter_app, length_app. Qed.
Definition more {A : Set} (k : A -> bool) (x : option A) :=
  match x with Some a => k a | None => false end.
Lemma lift_count {A : Set} (k : A -> bool) l : weight k (unbind l) = weight (more k) l.
Proof.
  unfold weight; induction l as [|[a|] l IH]; cbn [unbind flat_map filter more List.app] in *;
    try assumption; try reflexivity; destruct (k a); cbn [length]; [f_equal|]; exact IH.
Qed.

(** [k] marks the variable being forwarded. Its colour may be any
    [c] satisfying [R]. The other variables keep their colours even
    as we pass under fresh wires. *)
Definition coherent {A B : Set} (k : A -> bool) (f : A -> term S B) (rho : B -> colour)
  (sigma : colour -> A -> colour) :=
  forall x d, if k x
  then (agrees rho (f x) d <-> R d) /\ (forall c, sigma c x = c)
  else (forall c, agrees rho (f x) d <-> sigma c x = d).
Lemma coherent_up {A B : Set} (k : A -> bool) (f : A -> term S B) rho sigma d :
  coherent k f rho sigma ->
  coherent (more k) (up f) (extend rho d) (fun c => extend (sigma c) d).
Proof.
  intros H [x|] y; [|cbn; intros; reflexivity].
  specialize (H x y); cbn [more up extend]; destruct (k x).
  - rewrite raised; exact H.
  - intro; rewrite raised; apply H.
Qed.
Lemma term_transport {A B : Set} (k : A -> bool) (f : A -> term S B) rho sigma t d :
  coherent k f rho sigma ->
  ((forall c, R c -> agrees (sigma c) t d -> agrees rho (sub_term f t) d) /\
   (agrees rho (sub_term f t) d -> choice (weight k (names t)) (fun c => agrees (sigma c) t d))).
Proof.
  intros H; destruct t as [x | s xs].
  - specialize (H x d); cbn [names sub_term].
    unfold weight; cbn [filter]; destruct (k x).
    + destruct H as [E V]; split.
      * intros c K F; change (sigma c x = d) in F; rewrite V in F; subst d; apply E, K.
      * intro F; right; split; [cbn; lia | exists d; split; [apply E, F | apply V]].
    + split; [intros c _ F; apply (H c), F | intro F; left; intros c _; apply (H c), F].
  - cbn [sub_term agrees]; split; [auto | intro; left; auto].
Qed.

Lemma transport {A B : Set} (g : graph S A) (k : A -> bool) (f : A -> term S B) rho sigma :
  coherent k f rho sigma -> weight k (free_names g) <= 1 ->
  ((forall c, R c -> live g (sigma c) -> live (sub_graph f g) rho) /\
   (live (sub_graph f g) rho -> choice (weight k (free_names g)) (fun c => live g (sigma c)))).
Proof.
  revert B k f rho sigma; induction g; intros B k f rho sigma H W;
    cbn [sub_graph live free_names] in *; rewrite ?cat, ?lift_count in *.
  - split; [auto | intro; left; auto].
  - split.
    + intros c K [d [X Y]].
      exists d; split; eapply (proj1 (term_transport _ _ H)); eassumption.
    + intros [d [X Y]].
      pose proof (proj2 (term_transport _ _ H) X) as U.
      pose proof (proj2 (term_transport _ _ H) Y) as V.
      eapply weaken; [exact (combine W U V)|]. intros c D; exists d; exact D.
  - destruct (IHg1 _ _ _ _ _ H ltac:(lia)) as [L P].
    destruct (IHg2 _ _ _ _ _ H ltac:(lia)) as [M Q].
    split.
    + intros c D [X Y]; exact (conj (L c D X) (M c D Y)).
    + intros [X Y]; exact (combine W (P X) (Q Y)).
  - split.
    + intros c K [d F]; exists d; eapply (proj1 (IHg _ _ _ _ _ (coherent_up d H) W)); eassumption.
    + intros [d F]; eapply weaken; [exact (proj2 (IHg _ _ _ _ _ (coherent_up d H) W) F)|].
      intros c V; exists d; exact V.
Qed.
End Forward.

(** Linear use lets us reconstruct a colour for the eliminated wire.
    This gives both directions of [forward], including the one needed
    when a round chooses another representative of a graph. *)
Lemma release {A : Set} (rho : A -> colour) (t : term S A) (g : graph S (option A)) :
  occurrences (free_names g) = 1 ->
  (live (fresh (beside (equation (var None) (raise t)) g)) rho <->
   live (sub_graph (lower t) g) rho).
Proof.
  intro H; set (k := fun x : option A => match x with Some _ => false | None => true end).
  assert (W : weight k (free_names g) <= 1) by
    (change (occurrences (free_names g) <= 1); lia).
  assert (K : coherent (agrees rho t) k (lower t) rho (extend rho)).
  { intros [a|] d; cbn [k lower agrees extend]; intuition. }
  destruct (transport g K W) as [U V].
  assert (Z : exists c, agrees rho t c).
  { destruct t as [x | s xs]; [exists (rho x); reflexivity | exists (single s)].
    cbn [agrees]; destruct (pos s); reflexivity. }
  cbn [live]; split.
  - intros [d [[c [E F]] G]]; change (d = c) in E; subst d; apply (U c).
    + now rewrite raised in F.
    + exact G.
  - intro G; assert (J : exists c, agrees rho t c /\ live g (extend rho c)).
    { destruct (V G) as [B | [_ B]]; [destruct Z as [c D]; exists c; auto | exact B]. }
    destruct J as [c [T L]]; exists c; split.
    + exists c; split; [reflexivity | now rewrite raised].
    + exact L.
Qed.

Lemma invariant {A : Set} (g h : graph S A) : equivalent g h ->
  forall rho, live g rho <-> live h rho.
Proof.
  induction 1; intro rho; cbn [live];
    try solve [intuition | firstorder].
  apply release, H.
Qed.

Lemma opposite_rule {A : Set} (rho : A -> colour) s t (xs ys : list (term S A)) :
  pos s = true -> pos t = false ->
  live (equation (node s xs) (node t ys)) rho ->
  exists g, table s t = Some g.
Proof.
  intros P N [[[u v] D] [X Y]]; cbn [agrees proj1_sig fst snd] in *.
  rewrite P in X; rewrite N in Y; subst s t; destruct D as [E | K]; [congruence | assumption].
Qed.
End Colours.

(** Relabelling preserves polarity and all defined rules. Extra rules
    may appear in the target. On a coloured equation, [opposite_rule]
    shows that none of them can turn a skip into a contraction. *)
Section Replay.
Context {S T : Set} (pos : S -> bool) (table : S -> S -> option (graph@{Set Set Set Set} S nat))
 (i : S -> T) (pos' : T -> bool) (table' : T -> T -> option (graph@{Set Set Set Set} T nat)).
Hypotheses (polar : forall s, pos' (i s) = pos s)
 (active : forall p n g, table p n = Some g -> table' (i p) (i n) = Some (place i g)).

Lemma preserve_skip {A : Set} (rho : A -> colour table) (x y : term S A) :
  live pos (equation x y) rho -> encounter pos table x y = None ->
  encounter pos' table' (rename i x) (rename i y) = None.
Proof.
  destruct x as [|s xs], y as [|t ys]; try reflexivity.
  cbn [encounter rename]; rewrite !polar.
  destruct (pos s) eqn:P, (pos t) eqn:N; try reflexivity; intros L E.
  - destruct (opposite_rule P N L) as [g H]; rewrite H in E; discriminate.
  - assert (D : live pos (equation (node t ys) (node s xs)) rho)
      by (cbn [live] in *; firstorder).
    destruct (opposite_rule N P D) as [g H]; rewrite H in E; discriminate.
Qed.

Lemma fired {A : Set} (rho : A -> colour table) (x y : term S A) g :
  encounter pos table x y = Some g ->
  live pos (equation x y) rho /\
  encounter pos' table' (rename i x) (rename i y) = Some (place i g).
Proof.
  destruct x as [|s xs], y as [|t ys]; try discriminate.
  cbn [encounter rename]; rewrite !polar.
  destruct (pos s) eqn:P, (pos t) eqn:N; try discriminate;
    destruct (table _ _) as [h|] eqn:H; try discriminate;
    intro E; injection E as <-; split.
  1,3: exists (@join S table _ _ _ H); cbn [agrees]; rewrite P, N; split; reflexivity.
  all: rewrite (active H), <- map_app; cbn [option_map]; f_equal; apply (host_load i (node s xs)).
Qed.

(** Assuming the result can be coloured, recover a colouring for the
    source and replay the whole scan at the same cost. *)
Lemma replay_scan {A : Set} (g h : graph S A) w : scan pos table g w h -> forall rho,
  @live S pos table A h rho ->
  live pos g rho /\ scan pos' table' (place i g) w (place i h).
Proof.
  induction 1; intros rho L.
  - split; [constructor | constructor].
  - split; [exact L | apply RAMPortGraph.skip; eapply preserve_skip; eassumption].
  - destruct (fired rho x y H) as [K E]; split; [exact K | apply interact, E].
  - destruct L as [P Q]; destruct (IHscan1 _ P), (IHscan2 _ Q).
    split; [now split | now apply independent].
  - destruct L as [d D]; destruct (IHscan _ D).
    split; [now exists d | now apply inside].
Qed.

Lemma replay_round {A : Set} (g h : graph S A) w : round pos table g w h -> forall rho,
  @live S pos table A h rho ->
  live pos g rho /\ round pos' table' (place i g) w (place i h).
Proof.
  intros [g0 u v h0 w0 B U R E] rho L.
  apply (invariant pos E rho) in L.
  destruct (replay_scan R _ L) as [Q F].
  split; [apply (invariant pos B rho), Q|].
  eapply sweep; [apply equivalence, B | apply visible, U | exact F | apply equivalence, E].
Qed.

Lemma replay_path {A : Set} (g h : graph S A) d w :
  RAMPortTrace.path pos table g d w h -> forall rho,
  @live S pos table A h rho ->
  live pos g rho /\ RAMPortTrace.path pos' table' (place i g) d w (place i h).
Proof.
  induction 1; intros rho L; [split; [assumption | constructor]|].
  destruct (IHpath _ L) as [K Q].
  destruct (replay_round H _ K) as [P N].
  split; [assumption | eapply RAMPortTrace.step; eassumption].
Qed.

(** The answer itself supplies the final colour. *)
Theorem live_path (g : graph S unit) d w answer :
  RAMPortTrace.path pos table g d w (equation (node answer []) (var tt)) ->
  RAMPortTrace.path pos' table' (place i g) d w (equation (node (i answer) []) (var tt)).
Proof.
  intro H; set (c := single table answer).
  refine (proj2 (replay_path H (fun _ => c) _)).
  exists c; split; [cbn [agrees]; destruct (pos answer); reflexivity | reflexivity].
Qed.
End Replay.

Print Assumptions live_path.
