From Stdlib Require Import Lists.List Arith.PeanoNat NArith.BinNat Bool.Bool.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection
  PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require Import RadixPartitionRefinement RadixMinimize.
From PTSrk.ExplicitPTS.research Require RadixQuotient RadixRestriction RadixPacking.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A finite vector with a total read. Extraction builds each vector once. *)
Definition vector {A : Set} (d : A) (xs : list A) (i : nat) := nth i xs d.

(** The proposed order is untrusted. Appending the original alphabet means
    that even a proposal with duplicates or omissions gives a numbering.
    Only the first occurrence of a symbol receives a code. *)
Record numbering (L : Set) := Numbers {
  number : L -> nat;
  back : nat -> L;
  roundtrip : forall x, back (number x) = x
}.

Section Number.
Context {L : Set} (eqL : equality L) (xs : list L) (cover : forall x, In x xs)
  (d : L) (order : list N).
Definition arrange : numbering L.
Proof.
  pose (pick := vector d xs).
  pose (ys := map (fun j => pick (N.to_nat j)) order ++ xs).
  pose (get := vector d ys).
  pose (rows := map (fun i => (get i,i)) (seq 0 (length ys))).
  pose (find := index eqL rows).
  refine (@Numbers L (fun x => match find x with Some i => i | None => 0 end) get _).
  intro x.
  assert (I : In x ys) by (apply in_or_app; right; apply cover).
  destruct (In_nth _ _ d I) as [i [B E]].
  assert (F : In (x,i) rows).
  { apply in_map_iff; exists i; split; [now unfold get, vector; rewrite E|].
    apply in_seq; auto using Nat.le_0_l. }
  destruct (present eqL _ _ _ F) as [k H].
  unfold find; rewrite H; apply found, in_map_iff in H as [j [H _]]; congruence.
Defined.
End Number.

(** A negative symbol chooses a shift. A slot stores its owner as well as
    its graph, since another column can fill a hole in this column. *)
Definition shifts cut (offsets : list nat) n := nth (n - cut) offsets 0.
Definition slots {A : Type} span (entries : list (nat * (nat * A))) :=
  let read := index Nat.eq_dec entries in
  fun i => if i <? span then read i else None.

Section Table.
Context {L : Set} (eqL : equality L) (xs : list L) (pol : L -> bool).
Local Abbreviation rhs := (graph@{Set Set Set Set} L nat).
Context (original : L -> L -> option rhs) (rank : L -> nat).
Definition build (offsets : list nat) :=
  let cut := length (filter pol xs) in
  let base := shifts cut offsets in
  let entries := map (fun '(p,n,g) => (base (rank n) + rank p,(rank n,g)))
    (RadixPacking.cells xs pol original) in
  let read := slots (fold_left Nat.max offsets 0 + cut) entries in
  fun p n =>
    match read (base (rank n) + rank p) with
    | Some (owner,g) => if owner =? rank n then Some g else None
    | None => None
    end.

Definition same (x y : option rhs) : {x=y}+{x<>y}.
Proof. decide equality. apply graph_eq; [exact eqL|exact Nat.eq_dec]. Defined.

(** Compare complete graphs, including binders. A rule returning an empty
    graph differs from a missing rule. The polarity test also certifies
    that the two code ranges can be distinguished by one comparison. *)
Definition candidate (offsets : list nat) :=
  let positives := filter pol xs in
  let negatives := filter (fun n => negb (pol n)) xs in
  let cut := length positives in
  let pos := fun s => rank s <? cut in
  let probe := build offsets in
  if forallb (fun s => Bool.eqb (pos s) (pol s)) xs &&
     forallb (fun p => forallb (fun n =>
       if same (original p n) (probe p n) then true else false) negatives) positives
  then Some (pos,fun p n => if pos p && negb (pos n) then probe p n else None)
  else None.

Theorem exact_lookup offsets pos lookup
    (cover : forall s, In s xs)
    (polar : forall p n g, original p n = Some g -> pol p=true /\ pol n=false) :
  candidate offsets = Some (pos,lookup) ->
  (forall s, pos s = pol s) /\ (forall p n, lookup p n = original p n).
Proof.
  unfold candidate; destruct (_ && _) eqn:C; [|discriminate].
  apply andb_true_iff in C as [P T].
  rewrite forallb_forall in P,T.
  assert (Q : forall s, (rank s <? length (filter pol xs)) = pol s).
  { intro s; apply Bool.eqb_prop; exact (P s (cover s)). }
  intro H; injection H as H K; subst pos lookup; split; [exact Q|].
  intros p n; rewrite !Q.
  destruct (pol p && negb (pol n)) eqn:OK.
  - apply andb_true_iff in OK as [A B].
    specialize (T p (proj2 (filter_In _ _ _) (conj (cover p) A))).
    rewrite forallb_forall in T.
    specialize (T n (proj2 (filter_In _ _ _) (conj (cover n) B))).
    destruct (same _ _); congruence.
  - destruct (original p n) eqn:E; [|reflexivity].
    destruct (polar _ _ _ E) as [A B]; now rewrite A,B in OK.
Qed.
End Table.
Print Assumptions exact_lookup.

(** Use the image of the numbering as the machine alphabet. Its elements
    extract to integers. No out-of-range code can enter a Rocq trace. *)
Section Dense.
Context {L : Set} (a : numbering L).
Definition normalize i := number a (back a i).
Definition key := RadixQuotient.state normalize.
Definition encode (x : L) : key := exist _ (number a x) (f_equal (number a) (roundtrip a x)).
Definition decode (s : key) := back a (proj1_sig s).
Definition compare : equality key := @RadixRestriction.compare nat Nat.eq_dec normalize.
Lemma inverse x : decode (encode x) = x.
Proof. exact (roundtrip a x). Qed.
Lemma section_of s : encode (decode s) = s.
Proof. apply RadixQuotient.state_eq; [exact Nat.eq_dec|exact (proj2_sig s)]. Qed.

Context (xs : list L) (pol : L -> bool) (ar : L -> nat)
  (T : L -> L -> option (graph@{Set Set Set Set} L nat)).
Definition codes := map encode xs.
Definition positive s := pol (decode s).
Definition degree s := ar (decode s).
Definition raw p n := option_map (place encode) (T (decode p) (decode n)).
Definition prepare (offsets : list N) :=
  candidate compare codes positive raw (@proj1_sig nat _) (map N.to_nat offsets).

Lemma complete (cover : forall x, In x xs) s : In s codes.
Proof. apply in_map_iff; exists (decode s); split; [apply section_of|apply cover]. Qed.
Lemma ports s : degree (encode s) = ar s.
Proof. unfold degree; now rewrite inverse. Qed.

Context B (W : rules_well_formed pol ar T B) (cover : forall x, In x xs)
  offsets pos lookup (installed : prepare offsets = Some (pos,lookup)).
Lemma agreement : (forall s, pos s = positive s) /\ (forall p n, lookup p n = raw p n).
Proof.
  eapply exact_lookup; [apply complete, cover| |exact installed].
  intros p n g; unfold raw.
  destruct (T (decode p) (decode n)) eqn:E; [|discriminate].
  destruct (W E) as [P [N _]]; auto.
Qed.
Lemma signs s : pos (encode s) = pol s.
Proof. rewrite (proj1 agreement); unfold positive; now rewrite inverse. Qed.
Lemma translated p n :
  lookup (encode p) (encode n) = option_map (place encode) (T p n).
Proof. rewrite (proj2 agreement); unfold raw; now rewrite !inverse. Qed.

Theorem signature : rules_well_formed pos degree lookup B.
Proof.
  intros p n g; rewrite (proj2 agreement); unfold raw.
  destruct (T (decode p) (decode n)) as [h|] eqn:E; [|discriminate].
  intro H; injection H as H; subst g.
  pose proof (embedded encode pol pos ar degree T B _ _ _ signs ports W E) as R.
  now rewrite !section_of in R.
Qed.

Theorem path {X : Set} (g h : graph L X) d w :
  RAMPortTrace.path pol T g d w h ->
  RAMPortTrace.path pos lookup (place encode g) d w (place encode h).
Proof.
  induction 1; [constructor|].
  eapply RAMPortTrace.step; [|eassumption].
  eapply disjoint_round; [exact signs|apply translated|eassumption].
Qed.
End Dense.
Print Assumptions signature.
Print Assumptions path.
