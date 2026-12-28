From Stdlib Require Import Lists.List.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace
  RAMPortInjection PRAMPortSignature PRAMFiniteAlphabet.
From PTSrk.ExplicitPTS.research Require Import RadixPartitionRefinement
  RadixGenerate RadixClosedPath RadixQuotient.
From PTSrk.ExplicitPTS.research Require RadixFiniteCatalog.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** The fixed points of [project] are exactly the generated symbols.
    The fallback makes the function total. It is never used on a
    supported input or replacement. *)
Section Project.
Context {L : Set} (eqL : equality L) (xs : list L) (fallback : L).
Definition project :=
  let lookup := index eqL (map (fun x => (x,x)) xs) in
  fun x => match lookup x with Some y => y | None => fallback end.
Lemma project_inside x : In x xs -> project x = x.
Proof.
  intro H; unfold project.
  assert (K : In (x,x) (map (fun t => (t,t)) xs)) by (apply in_map_iff; exists x; auto).
  destruct (present eqL _ _ _ K) as [v E]; rewrite E.
  apply found, in_map_iff in E as [t [F _]]; congruence.
Qed.
Lemma project_range : In fallback xs -> forall x, In (project x) xs.
Proof.
  intros D x; unfold project; destruct (index _ _ _) eqn:E; [|exact D].
  apply found, in_map_iff in E as [t [F K]]; congruence.
Qed.
Lemma project_fixed : In fallback xs -> forall x, project (project x) = project x.
Proof. intros D x; apply project_inside, project_range, D. Qed.
End Project.

Section Restrict.
Context {L : Set} (eqL : equality L) (xs : list L)
  (f : L -> L) (I : forall x, f (f x) = f x)
  (inside : forall x, In x xs -> f x = x)
  (range : forall x, In (f x) xs).
Local Abbreviation keep := (fun x => In x xs).
Local Abbreviation code := (@encode L f I).

Lemma retained (s : state f) : In (decode s) xs.
Proof. destruct s as [x H]; cbn [decode proj1_sig]; rewrite <- H; apply range. Qed.
Definition compare (x y : state f) : {x = y} + {x <> y}.
Proof.
  destruct (eqL (decode x) (decode y)); [left; now apply state_eq|right; congruence].
Defined.
Definition alphabet : RadixFiniteCatalog.alphabet (state f).
Proof.
  refine (@RadixFiniteCatalog.catalog _ (map code xs) _ compare).
  intro s; apply in_map_iff; exists (decode s); split;
    [now apply section_of | apply retained].
Defined.

Context (pol : L -> bool) (ar : L -> nat)
  (T : L -> L -> option (graph@{Set Set Set Set} L nat)) (C : RadixGenerate.closed T xs).

Lemma ports {A : Set} (t : term L A) : supported keep t ->
  term_arity (@degree L f ar) (rename code t) = term_arity ar t.
Proof.
  induction t using terms; [reflexivity|].
  rewrite node_ok; intros [P K].
  cbn [term_arity rename]; rewrite length_map.
  assert (E : @degree L f ar (code s) = ar s) by (change (ar (f s) = ar s); now rewrite inside).
  rewrite E.
  f_equal; induction H; [reflexivity|].
  inversion K; subst; cbn [map forallb]; f_equal; auto.
Qed.
Lemma arities {A : Set} (g : graph L A) : contained keep g ->
  graph_arity (@degree L f ar) (place code g) = graph_arity ar g.
Proof.
  induction g; cbn [place graph_arity]; [reflexivity| | |apply IHg].
  - rewrite equation_ok; intros [X Y]; now rewrite (ports X), (ports Y).
  - rewrite beside_ok; intros [X Y]; now rewrite (IHg1 X), (IHg2 Y).
Qed.

Theorem signature B : rules_well_formed pol ar T B ->
  rules_well_formed (@positive L f pol) (@degree L f ar) (@table L f I T) B.
Proof.
  intros W p n g; unfold table.
  destruct (T (decode p) (decode n)) as [u|] eqn:E; [|discriminate].
  intro H; injection H as <-.
  pose proof (@C _ _ _ (retained p) (retained n) E) as K.
  assert (D : contained keep u) by (apply Forall_forall; exact K).
  rewrite boundary, bound_wires, (arities D), allocation; exact (W _ _ _ E).
Qed.

Theorem path {A : Set} (g h : graph L A) d w : incl (graph_symbols g) xs ->
  RAMPortTrace.path pol T g d w h ->
  RAMPortTrace.path (@positive L f pol) (@table L f I T) (place code g) d w (place code h).
Proof.
  apply (@RadixClosedPath.path L _ keep code pol (@positive L f pol) T (@table L f I T)).
  - exact C.
  - intros s K; change (pol (f s) = pol s); now rewrite inside.
  - intros p n P N; unfold table, decode, encode; cbn [proj1_sig].
    now rewrite (inside p P), (inside n N).
Qed.
End Restrict.

(** Each input bit adds a single agent on the left. The controller,
    continuation and end marker are already in the empty stream. *)
Theorem serial_public {L : Set} (entry : list bool -> graph L unit)
  (digit : forall b, exists s, forall bs, exists t r,
    entry bs = equation t r /\ entry (b::bs) = equation (node s [t]) r) bs :
  incl (graph_symbols (entry bs))
       (graph_symbols (entry []) ++ graph_symbols (entry [false;true])).
Proof.
  assert (step : forall b, exists s, forall tail,
            graph_symbols (entry (b::tail)) = s :: graph_symbols (entry tail)).
  { intro b; destruct (digit b) as [s D]; exists s; intro tail.
    destruct (D tail) as [t [r [E F]]]; rewrite E,F.
    cbn [graph_symbols term_symbols flat_map List.app]; now rewrite app_nil_r. }
  destruct (step false) as [zero Z], (step true) as [one O].
  rewrite Z, O; induction bs as [|[] bs IH]; intros x H.
  - now apply in_or_app; left.
  - rewrite O in H; destruct H as [<-|H]; [apply in_or_app; right; right; now left|auto].
  - rewrite Z in H; destruct H as [<-|H]; [apply in_or_app; right; now left|auto].
Qed.
Print Assumptions signature.
Print Assumptions path.
Print Assumptions serial_public.
