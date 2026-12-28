From Stdlib Require Import Lists.List Arith.Wf_nat Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph PRAMFiniteAlphabet.
From PTSrk.ExplicitPTS.research Require Import RadixPartitionRefinement.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A batch consists of the labels discovered in the preceding pass.
    Pair each new positive with all known negatives, and each earlier
    positive with just the new negatives. The two rectangles are disjoint.
    No pair of earlier labels is examined again. *)
Section Generate.
Context {L : Set} (eqL : equality L) (pol : L -> bool)
  (T : L -> L -> option (graph@{Set Set Set Set} L nat)).

Definition fresh_labels (seen candidates : list L) :=
  nodup eqL (filter (fun x => if in_dec eqL x seen then false else true) candidates).
Lemma fresh_spec seen candidates x :
  In x (fresh_labels seen candidates) <-> In x candidates /\ ~ In x seen.
Proof.
  unfold fresh_labels; rewrite nodup_In, filter_In.
  destruct (in_dec eqL x seen); intuition discriminate.
Qed.
Lemma no_duplicates seen candidates : NoDup seen ->
  NoDup (fresh_labels seen candidates ++ seen).
Proof.
  intro H; apply NoDup_app; [apply NoDup_nodup | exact H |].
  intros x I; now apply fresh_spec in I as [_ N].
Qed.

Definition output_labels p n :=
  match T p n with Some g => graph_symbols g | None => [] end.
Definition rectangle (left right : list L) :=
  let negatives := filter (fun n => negb (pol n)) right in
  flat_map (fun p => flat_map (output_labels p) negatives) (filter pol left).
Definition emitted (old batch : list L) :=
  rectangle batch (batch ++ old) ++ rectangle old batch.
Definition advances (xs ys : list L) :=
  forall p n g, In p xs -> In n xs -> T p n = Some g -> incl (graph_symbols g) ys.
Definition closed xs := advances xs xs.

Lemma rectangle_in left right x :
  In x (rectangle left right) <->
  exists p n g, (In p left /\ pol p = true) /\ (In n right /\ pol n = false) /\
                 T p n = Some g /\ In x (graph_symbols g).
Proof.
  unfold rectangle; split.
  - intro I; apply in_flat_map in I as [p [P I]]; apply in_flat_map in I as [n [N I]].
    apply filter_In in P; apply filter_In in N as [N K]; apply Bool.negb_true_iff in K.
    unfold output_labels in I; destruct (T p n) as [g|] eqn:E; [|contradiction].
    exists p,n,g; auto.
  - intros [p [n [g [P [[N K] [E X]]]]]].
    apply in_flat_map; exists p; split; [now apply filter_In|].
    apply in_flat_map; exists n; split.
    + apply filter_In; now rewrite K.
    + unfold output_labels; now rewrite E.
Qed.

Lemma emitted_in old batch ys : closed ys -> incl (batch ++ old) ys ->
  incl (emitted old batch) ys.
Proof.
  intros C I x X; unfold emitted in X; apply in_app_iff in X.
  destruct X as [X|X]; apply rectangle_in in X as [p [n [g [[P _] [[N _] [E H]]]]]];
    eapply C; [apply I|apply I|exact E|exact H|apply I|apply I|exact E|exact H];
    auto using in_or_app.
Qed.

Hypothesis polar : forall p n g, T p n = Some g -> pol p = true /\ pol n = false.
Lemma advance old batch : advances old (batch ++ old) ->
  advances (batch ++ old) (fresh_labels (batch ++ old) (emitted old batch) ++ (batch ++ old)).
Proof.
  intros Prev p n g P N E x X; apply in_or_app.
  destruct (in_dec eqL x (batch ++ old)) as [I|I]; [now right|].
  left; apply fresh_spec; split; [|assumption].
  destruct (polar E) as [U V].
  unfold emitted; apply in_or_app; apply in_app_iff in P as [P|P].
  - left; apply rectangle_in; exists p,n,g; auto.
  - apply in_app_iff in N as [N|N].
    + right; apply rectangle_in; exists p,n,g; auto.
    + exfalso; apply I; exact (@Prev p n g P N E x X).
Qed.

(** The finite catalog is needed only for a proof of termination. No
    initial enumeration, numerical fuel or tape is passed to the loop. *)
Definition progress (more old : list L) := NoDup more /\ length old < length more.
Hypothesis finite : exists xs : list L, forall x, In x xs.
Lemma terminates : well_founded progress.
Proof.
  destruct finite as [xs cover].
  apply (well_founded_lt_compat _ (fun ys : list L => length xs - length ys)).
  intros ys zs [D E]; assert (length ys <= length xs) by
    (apply NoDup_incl_length; [assumption | intros x _; apply cover]).
  lia.
Defined.

Definition least (start result : list L) :=
  NoDup result /\ incl start result /\ closed result /\
  forall ys, closed ys -> incl start ys -> incl result ys.

Definition visit : forall old batch, NoDup (batch ++ old) -> advances old (batch ++ old) ->
  { result | least (batch ++ old) result }.
Proof.
  refine (well_founded_induction_type terminates
    (fun old => forall batch, NoDup (batch ++ old) -> advances old (batch ++ old) ->
                   { result | least (batch ++ old) result }) _).
  intros old recur [|a rest] D H.
  - exists old; cbn in *; repeat split; auto using incl_refl.
  - set (seen := (a :: rest) ++ old) in *.
    set (next := fresh_labels seen (emitted old (a :: rest))).
    assert (step : progress seen old).
    { split; [exact D|unfold seen; rewrite length_app; cbn; lia]. }
    destruct (recur seen step next (no_duplicates _ D) (@advance old (a :: rest) H))
      as [result [R [I [C Min]]]].
    exists result; split; [exact R|]; split.
    + intros x X; apply I, in_or_app; now right.
    + split; [exact C|]; intros ys K J; apply Min; [assumption|].
      intros x X; apply in_app_iff in X as [X|X]; [|now apply J].
      apply fresh_spec in X as [X _]; eapply emitted_in; eassumption.
Defined.

Definition generate (public : list L) : list L :=
  proj1_sig (@visit [] (nodup eqL public)
    (ltac:(rewrite app_nil_r; apply NoDup_nodup)) (ltac:(intros p n g H; contradiction))).
Theorem generated public : least public (generate public).
Proof.
  unfold generate; destruct (@visit _ _ _ _) as [xs [D [I [C M]]]].
  cbn [proj1_sig]; rewrite app_nil_r in I,M; split; [assumption|]; split.
  - intros x X; apply I, nodup_In, X.
  - split; [assumption|]; intros ys K J; apply M; [assumption|].
    intros x X; apply J; now apply nodup_In in X.
Qed.
End Generate.
Print Assumptions generated.
