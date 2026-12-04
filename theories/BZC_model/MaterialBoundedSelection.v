(** Internal material deductions for bounded selection. Proofs inhabit the
    ORIGINAL MaterialSetTheory.derives BZC; no Ens truth is used to derive
    a sentence and no native denotation/choice theorem is imported. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas
  BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialLogic.

Module MaterialBoundedSelection.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Import M MaterialLogic.MaterialLogic.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).

Ltac mhyp := solve [apply d_hyp; cbn [List.In List.map]; auto 12].
Ltac mlift P := eapply weakening; [exact P |cbn [List.In List.map]; intuition].

Definition inhabitedF {n} (A : Fin n) : Formula n := ex (member v0 (fsucc A)).
Definition nonempty_subsetsF {n} (N Q : Fin n) : Formula n :=
  all (iffF (member v0 (fsucc N))
    (conj (member v0 (fsucc Q))
      (ex (conj (member v0 v1) (equal v0 v0))))).
Definition nonempty_predicate {n} : Bounded.Formula (S n) :=
  Bounded.ex v0 (Bounded.equal v0 v0).

Theorem nonempty_subsets_have_choice n (Q N : Fin n) :
  derives Z.BZC n nil (impl (nonempty_subsetsF N Q)
    (ex (Z.choiceFunctionF (fsucc N) v0))).
Proof.
  apply d_impl.
  assert (HC : derives Z.BZC n (nonempty_subsetsF N Q :: nil)
    (impl (all (impl (member v0 (fsucc N)) (inhabitedF v0)))
      (ex (Z.choiceFunctionF (fsucc N) v0)))).
  { exact (d_specialize Z.BZC n _ _ N (d_axiom Z.BZC n _ _ (Z.bzc_choice n))). }
  eapply d_apply; [exact HC |]; apply d_all, d_impl.
  assert (HS : derives Z.BZC (S n)
    (member v0 (fsucc N) :: map shift (nonempty_subsetsF N Q :: nil))
    (conj (member v0 (fsucc Q)) (ex (conj (member v0 v1) (equal v0 v0))))).
  { eapply d_apply.
    - assert (HN : derives Z.BZC (S n)
        (member v0 (fsucc N) :: map shift (nonempty_subsetsF N Q :: nil))
        (nonempty_subsetsF (fsucc N) (fsucc Q))) by mhyp.
      exact (d_and_left _ _ _ _ _ (d_specialize _ _ _ _ v0 HN)).
    - mhyp. }
  eapply d_exists_elim; [eapply d_and_right; exact HS |].
  apply (d_exists _ _ _ _ v0); cbn [instantiate rename]; eapply d_and_left; mhyp.
Qed.

Theorem nonempty_subsets_exist n (Q : Fin n) :
  derives Z.BZC n nil (ex (nonempty_subsetsF v0 (fsucc Q))).
Proof.
  change (derives Z.BZC n nil (bounded_separation Q (@nonempty_predicate n))).
  apply d_axiom, Z.bzc_zermelo, Z.bz_separation.
Qed.

Definition selector_existsF {n} (Y : Fin n) : Formula n :=
  ex (conj (Z.powerF v0 (fsucc Y))
    (ex (conj (nonempty_subsetsF v0 v1) (ex (Z.choiceFunctionF v1 v0))))).
Theorem bounded_subset_selector_exists n (Y : Fin n) :
  derives Z.BZC n nil (selector_existsF Y).
Proof.
  assert (HP : derives Z.BZC n nil (ex (Z.powerF v0 (fsucc Y)))).
  { exact (d_specialize Z.BZC n nil _ Y (d_axiom Z.BZC n nil _
      (Z.bzc_zermelo n _ (Z.bz_powerset n)))). }
  eapply d_exists_elim; [exact HP |].
  apply (d_exists _ _ _ _ v0); cbn [instantiate shift rename]; apply d_and; [mhyp |].
  eapply d_exists_elim.
  - apply closed_in_context, (nonempty_subsets_exist (S n) v0).
  - apply (d_exists _ _ _ _ v0); cbn [instantiate shift rename]; apply d_and; [mhyp |].
    eapply d_apply.
    + apply closed_in_context, (nonempty_subsets_have_choice (S (S n)) v1 v0).
    + mhyp.
Qed.

(** p has the tested value first, followed by the ambient parameters.
    The construction theorem below inserts the new fiber set after that
    value, so the separated set never occurs in its own defining predicate. *)
Definition atomF {n} (p : Bounded.Formula (S n)) (x : Fin n) := instantiate (embed_bounded p) x.
Definition fiberF {n} (p : Bounded.Formula (S n)) (Y K : Fin n) :=
  all (iffF (member v0 (fsucc K)) (conj (member v0 (fsucc Y)) (embed_bounded p))).
Lemma fiber_shift {n} p (Y K : Fin n) :
  shift (fiberF p Y K) = fiberF (rename_formula (weak (@fsucc n)) p) (fsucc Y) (fsucc K).
Proof. unfold shift, fiberF; cbn [rename]; rewrite embed_rename; reflexivity. Qed.
Lemma atom_shift {n} p (x : Fin n) :
  shift (atomF p x) = atomF (rename_formula (weak (@fsucc n)) p) (fsucc x).
Proof. unfold shift, atomF; rewrite embed_rename, instantiate_rename; reflexivity. Qed.

Lemma fiber_member n G p (Y K x : Fin n) :
  derives Z.BZC n G (fiberF p Y K) -> derives Z.BZC n G (member x K) ->
  derives Z.BZC n G (conj (member x Y) (atomF p x)).
Proof.
  intros HF Hx; eapply d_apply; [|exact Hx].
  exact (d_and_left _ _ _ _ _ (d_specialize _ _ _ _ x HF)).
Qed.
Lemma fiber_intro n G p (Y K x : Fin n) :
  derives Z.BZC n G (fiberF p Y K) ->
  derives Z.BZC n G (conj (member x Y) (atomF p x)) -> derives Z.BZC n G (member x K).
Proof.
  intros HF Hx; eapply d_apply; [|exact Hx].
  exact (d_and_right _ _ _ _ _ (d_specialize _ _ _ _ x HF)).
Qed.

Theorem fiber_extensionality n p (Y K L : Fin n) :
  derives Z.BZC n nil (impl (fiberF p Y K) (impl (fiberF p Y L) (equal K L))).
Proof.
  apply d_impl, d_impl.
  assert (HE : derives Z.BZC n (fiberF p Y L :: fiberF p Y K :: nil)
    (impl (all (iffF (member v0 (fsucc K)) (member v0 (fsucc L)))) (equal K L))).
  { exact (d_specialize _ _ _ _ L (d_specialize _ _ _ _ K
      (d_axiom Z.BZC n _ _ (Z.bzc_zermelo n _ (Z.bz_extensionality n))))). }
  eapply d_apply; [exact HE |]; apply d_all, d_and; apply d_impl.
  - eapply fiber_intro; [rewrite <- fiber_shift; mhyp |].
    eapply fiber_member with (K := fsucc K); [rewrite <- fiber_shift; mhyp |mhyp].
  - eapply fiber_intro; [rewrite <- fiber_shift; mhyp |].
    eapply fiber_member with (K := fsucc L); [rewrite <- fiber_shift; mhyp |mhyp].
Qed.

Theorem bounded_fiber_exists n p (Y : Fin n) :
  derives Z.BZC n nil (ex (fiberF (rename_formula (weak (@fsucc n)) p) (fsucc Y) v0)).
Proof.
  unfold fiberF; rewrite embed_rename.
  change (derives Z.BZC n nil (bounded_separation Y p)).
  apply d_axiom, Z.bzc_zermelo, Z.bz_separation.
Qed.

Lemma fiber_subset n p (Y K : Fin n) :
  derives Z.BZC n nil (impl (fiberF p Y K) (Z.subsetF K Y)).
Proof.
  apply d_impl, d_all, d_impl; eapply d_and_left.
  eapply fiber_member with (K := fsucc K); [rewrite <- fiber_shift; mhyp |mhyp].
Qed.
Lemma fiber_inhabited n p (Y K : Fin n) :
  derives Z.BZC n nil (impl (fiberF p Y K)
    (impl (ex (conj (member v0 (fsucc Y)) (embed_bounded p))) (inhabitedF K))).
Proof.
  apply d_impl, d_impl; eapply d_exists_elim; [mhyp |].
  apply (d_exists _ _ _ _ v0); cbn [instantiate rename].
  change (derives Z.BZC (S n)
    (conj (member v0 (fsucc Y)) (embed_bounded p) :: map shift
      (ex (conj (member v0 (fsucc Y)) (embed_bounded p)) :: fiberF p Y K :: nil))
    (member v0 (fsucc K))).
  eapply fiber_intro with (p := rename_formula (weak (@fsucc n)) p) (Y := fsucc Y);
    [rewrite <- fiber_shift; mhyp |].
  unfold atomF; rewrite embed_rename, instantiate_insert; mhyp.
Qed.

Lemma nonempty_subset_member n G (Q N K : Fin n) :
  derives Z.BZC n G (nonempty_subsetsF N Q) -> derives Z.BZC n G (member K Q) ->
  derives Z.BZC n G (inhabitedF K) -> derives Z.BZC n G (member K N).
Proof.
  intros HN HK HE; eapply d_apply; [exact (d_and_right _ _ _ _ _ (d_specialize _ _ _ _ K HN)) |].
  apply d_and; [exact HK |].
  eapply d_exists_elim; [exact HE |]; apply (d_exists _ _ _ _ v0).
  cbn [instantiate rename]; apply d_and; [mhyp |apply d_reflexivity].
Qed.
Lemma power_member n G (Q Y K : Fin n) :
  derives Z.BZC n G (Z.powerF Q Y) -> derives Z.BZC n G (Z.subsetF K Y) ->
  derives Z.BZC n G (member K Q).
Proof.
  intros HP HS; eapply d_apply; [exact (d_and_right _ _ _ _ _ (d_specialize _ _ _ _ K HP)) |exact HS].
Qed.
Lemma choice_total n G (N c K : Fin n) :
  derives Z.BZC n G (Z.choiceFunctionF N c) -> derives Z.BZC n G (member K N) ->
  derives Z.BZC n G (ex (Z.applicationF (fsucc c) (fsucc K) v0)).
Proof.
  intros HC HK; eapply d_apply;
    [exact (d_specialize _ _ _ _ K (d_and_left _ _ _ _ _ (d_and_left _ _ _ _ _ HC))) |exact HK].
Qed.
Lemma choice_member n G (N c K y : Fin n) :
  derives Z.BZC n G (Z.choiceFunctionF N c) -> derives Z.BZC n G (Z.applicationF c K y) ->
  derives Z.BZC n G (member y K).
Proof.
  intros HC HA; eapply d_and_right; eapply d_apply; [|exact HA].
  exact (d_specialize _ _ _ _ y (d_specialize _ _ _ _ K
    (d_and_left _ _ _ _ _ (d_and_right _ _ _ _ _ (d_and_left _ _ _ _ _ HC))))).
Qed.
Lemma choice_unique n G (N c K y z : Fin n) :
  derives Z.BZC n G (Z.choiceFunctionF N c) ->
  derives Z.BZC n G (Z.applicationF c K y) -> derives Z.BZC n G (Z.applicationF c K z) ->
  derives Z.BZC n G (equal y z).
Proof.
  intros HC Hy Hz; eapply d_apply; [|exact Hz]; eapply d_apply; [|exact Hy].
  exact (d_specialize _ _ _ _ z (d_specialize _ _ _ _ y (d_specialize _ _ _ _ K
    (d_and_right _ _ _ _ _ (d_and_right _ _ _ _ _ (d_and_left _ _ _ _ _ HC)))))).
Qed.

Definition selectedF {n} (p : Bounded.Formula (S n)) (Y Q c y : Fin n) :=
  ex (conj (member v0 (fsucc Q))
    (conj (fiberF (rename_formula (weak (@fsucc n)) p) (fsucc Y) v0)
      (Z.applicationF (fsucc c) v0 (fsucc y)))).

Lemma selected_rename {n m} p (Y Q c y : Fin n) (f : Fin n -> Fin m) :
  rename f (selectedF p Y Q c y) =
  selectedF (rename_formula (weak f) p) (f Y) (f Q) (f c) (f y).
Proof.
  unfold selectedF, fiberF, iffF; cbn [rename]; rewrite !embed_rename, !rename_comp.
  assert (E : rename (fun i : Fin (S n) => weak (weak f) (weak fsucc i))
      (embed_bounded p) =
    rename (fun i : Fin (S n) => weak fsucc (weak f i)) (embed_bounded p)).
  { apply rename_ext; intro i; dependent elimination i; reflexivity. }
  rewrite E; reflexivity.
Qed.
Lemma selected_shift {n} p (Y Q c y : Fin n) :
  shift (selectedF p Y Q c y) =
  selectedF (rename_formula (weak (@fsucc n)) p) (fsucc Y) (fsucc Q) (fsucc c) (fsucc y).
Proof. apply selected_rename. Qed.

Lemma selected_intro n G p (Y Q c K y : Fin n) :
  derives Z.BZC n G (member K Q) -> derives Z.BZC n G (fiberF p Y K) ->
  derives Z.BZC n G (Z.applicationF c K y) -> derives Z.BZC n G (selectedF p Y Q c y).
Proof.
  intros HK HF HA; apply (d_exists _ _ _ _ K).
  unfold instantiate, fiberF, iffF; cbn [rename]; rewrite !embed_rename, !rename_comp.
  assert (E : rename (fun i : Fin (S n) =>
      weak (fin_match K (fun i => i)) (weak fsucc i)) (embed_bounded p) = embed_bounded p).
  { transitivity (rename (fun i => i) (embed_bounded p));
      [apply rename_ext; intro i; dependent elimination i; reflexivity |apply rename_id]. }
  rewrite E; apply d_and; [exact HK |apply d_and; assumption].
Qed.

Definition selected_existsF {n} (p : Bounded.Formula (S n)) (Y Q c : Fin n) :=
  ex (selectedF (rename_formula (weak (@fsucc n)) p) (fsucc Y) (fsucc Q) (fsucc c) v0).
Lemma selected_exists_shift {n} p (Y Q c : Fin n) :
  shift (selected_existsF p Y Q c) =
  selected_existsF (rename_formula (weak (@fsucc n)) p) (fsucc Y) (fsucc Q) (fsucc c).
Proof.
  unfold selected_existsF, shift; cbn [rename]; rewrite selected_rename.
  f_equal; f_equal; rewrite !bounded_rename_comp.
  apply bounded_rename_ext; intro i; dependent elimination i; reflexivity.
Qed.

Theorem selected_value n p (Y Q N c y : Fin n) :
  derives Z.BZC n nil (impl (Z.choiceFunctionF N c)
    (impl (selectedF p Y Q c y) (conj (member y Y) (atomF p y)))).
Proof.
  apply d_impl, d_impl.
  assert (HS : derives Z.BZC n
    (selectedF p Y Q c y :: Z.choiceFunctionF N c :: nil) (selectedF p Y Q c y)) by mhyp.
  eapply d_exists_elim; [exact HS |].
  change (shift (conj (member y Y) (atomF p y))) with
    (conj (member (fsucc y) (fsucc Y)) (shift (atomF p y))).
  rewrite atom_shift.
  eapply fiber_member with (K := v0).
  - eapply d_and_left; eapply d_and_right; mhyp.
  - eapply choice_member with (N := fsucc N) (c := fsucc c); [mhyp |].
    eapply d_and_right; eapply d_and_right; mhyp.
Qed.

Lemma choice_fiber_unique n G p (Y N c K L y z : Fin n) :
  derives Z.BZC n G (fiberF p Y K) -> derives Z.BZC n G (fiberF p Y L) ->
  derives Z.BZC n G (Z.choiceFunctionF N c) ->
  derives Z.BZC n G (Z.applicationF c K y) ->
  derives Z.BZC n G (Z.applicationF c L z) -> derives Z.BZC n G (equal y z).
Proof.
  intros HK HL HC Hy Hz.
  assert (E : derives Z.BZC n G (equal K L)).
  { eapply d_apply; [|exact HL]; eapply d_apply; [|exact HK].
    apply closed_in_context, fiber_extensionality. }
  eapply choice_unique; [exact HC |exact Hy |].
  exact (d_equality Z.BZC n G (Z.applicationF (fsucc c) v0 (fsucc z)) L K
    (equality_symmetric _ _ _ _ _ E) Hz).
Qed.

Theorem selected_unique n p (Y Q N c y z : Fin n) :
  derives Z.BZC n nil (impl (Z.choiceFunctionF N c)
    (impl (selectedF p Y Q c y) (impl (selectedF p Y Q c z) (equal y z)))).
Proof.
  apply d_impl, d_impl, d_impl.
  assert (HY : derives Z.BZC n
    (selectedF p Y Q c z :: selectedF p Y Q c y :: Z.choiceFunctionF N c :: nil)
    (selectedF p Y Q c y)) by mhyp.
  eapply d_exists_elim; [exact HY |].
  assert (HZ : derives Z.BZC (S n)
    (conj (member v0 (fsucc Q))
      (conj (fiberF (rename_formula (weak (@fsucc n)) p) (fsucc Y) v0)
        (Z.applicationF (fsucc c) v0 (fsucc y))) ::
      map shift (selectedF p Y Q c z :: selectedF p Y Q c y :: Z.choiceFunctionF N c :: nil))
    (selectedF (rename_formula (weak (@fsucc n)) p)
      (fsucc Y) (fsucc Q) (fsucc c) (fsucc z))).
  { rewrite <- selected_shift; mhyp. }
  eapply d_exists_elim; [exact HZ |].
  eapply choice_fiber_unique with
    (p := rename_formula (weak (@fsucc (S n))) (rename_formula (weak (@fsucc n)) p))
    (Y := fsucc (fsucc Y)) (N := fsucc (fsucc N))
    (c := fsucc (fsucc c)) (K := v1) (L := v0).
  - rewrite <- fiber_shift; eapply d_and_left; eapply d_and_right.
    cbn [List.map shift rename]; mhyp.
  - eapply d_and_left; eapply d_and_right; mhyp.
  - mhyp.
  - eapply d_and_right; eapply d_and_right; cbn [List.map shift rename]; mhyp.
  - eapply d_and_right; eapply d_and_right; mhyp.
Qed.

Theorem fiber_selected_total n p (Y Q N c K : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q Y)
    (impl (nonempty_subsetsF N Q) (impl (Z.choiceFunctionF N c)
      (impl (fiberF p Y K) (impl (inhabitedF K) (selected_existsF p Y Q c)))))).
Proof.
  apply d_impl, d_impl, d_impl, d_impl, d_impl.
  assert (HK : derives Z.BZC n
    (inhabitedF K :: fiberF p Y K :: Z.choiceFunctionF N c ::
      nonempty_subsetsF N Q :: Z.powerF Q Y :: nil) (member K Q)).
  { eapply power_member; [mhyp |].
    eapply d_apply; [apply closed_in_context, fiber_subset |mhyp]. }
  eapply cut; [exact HK |].
  assert (HA : derives Z.BZC n
    (member K Q :: inhabitedF K :: fiberF p Y K :: Z.choiceFunctionF N c ::
      nonempty_subsetsF N Q :: Z.powerF Q Y :: nil)
    (ex (Z.applicationF (fsucc c) (fsucc K) v0))).
  { eapply choice_total with (N := N); [mhyp |].
    eapply nonempty_subset_member; mhyp. }
  eapply d_exists_elim; [exact HA |].
  unfold selected_existsF; apply exists_shift_intro.
  eapply selected_intro with (K := fsucc K).
  - mhyp.
  - rewrite <- fiber_shift; mhyp.
  - mhyp.
Qed.

Theorem selected_total n p (Y Q N c : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q Y)
    (impl (nonempty_subsetsF N Q) (impl (Z.choiceFunctionF N c)
      (impl (ex (conj (member v0 (fsucc Y)) (embed_bounded p)))
        (selected_existsF p Y Q c))))).
Proof.
  apply d_impl, d_impl, d_impl, d_impl.
  eapply d_exists_elim; [apply closed_in_context, bounded_fiber_exists |].
  rewrite selected_exists_shift.
  eapply d_apply.
  - eapply d_apply.
    + eapply d_apply.
      * eapply d_apply.
        -- eapply d_apply.
           ++ apply closed_in_context, (fiber_selected_total (S n)
                (rename_formula (weak (@fsucc n)) p)
                (fsucc Y) (fsucc Q) (fsucc N) (fsucc c) v0).
           ++ mhyp.
        -- mhyp.
      * mhyp.
    + mhyp.
  - eapply d_apply.
    + eapply d_apply; [apply closed_in_context, fiber_inhabited |mhyp].
    + rewrite embed_rename; cbn [List.map shift rename]; mhyp.
Qed.

Definition bounded_fiberF {n} (p : Bounded.Formula (S n)) (Y K : Fin n) :=
  Bounded.conj
    (Bounded.all K (Bounded.conj (Bounded.member v0 (fsucc Y)) p))
    (Bounded.all Y (Bounded.impl p (Bounded.member v0 (fsucc K)))).

Lemma atom_insert {n} (p : Bounded.Formula (S n)) :
  atomF (rename_formula (weak (@fsucc n)) p) v0 = embed_bounded p.
Proof. unfold atomF; rewrite embed_rename, instantiate_insert; reflexivity. Qed.

Lemma bounded_fiber_member n G p (Y K x : Fin n) :
  derives Z.BZC n G (embed_bounded (bounded_fiberF p Y K)) ->
  derives Z.BZC n G (member x K) ->
  derives Z.BZC n G (conj (member x Y) (atomF p x)).
Proof.
  intros HF HK; eapply d_apply; [|exact HK].
  exact (d_specialize _ _ _ _ x (d_and_left _ _ _ _ _ HF)).
Qed.
Lemma bounded_fiber_intro n G p (Y K x : Fin n) :
  derives Z.BZC n G (embed_bounded (bounded_fiberF p Y K)) ->
  derives Z.BZC n G (conj (member x Y) (atomF p x)) ->
  derives Z.BZC n G (member x K).
Proof.
  intros HF HP; eapply d_apply; [|exact (d_and_right _ _ _ _ _ HP)].
  eapply d_apply; [|exact (d_and_left _ _ _ _ _ HP)].
  exact (d_specialize _ _ _ _ x (d_and_right _ _ _ _ _ HF)).
Qed.

Lemma bounded_fiber_shift {n} p (Y K : Fin n) :
  shift (embed_bounded (bounded_fiberF p Y K)) =
  embed_bounded (bounded_fiberF (rename_formula (weak (@fsucc n)) p) (fsucc Y) (fsucc K)).
Proof. unfold shift; rewrite <- embed_rename; reflexivity. Qed.

Theorem bounded_fiber_equivalent n p (Y K : Fin n) :
  derives Z.BZC n nil (iffF (embed_bounded (bounded_fiberF p Y K)) (fiberF p Y K)).
Proof.
  apply d_and; apply d_impl.
  - apply d_all, d_and; apply d_impl.
    + rewrite <- (atom_insert p).
      eapply bounded_fiber_member with (K := fsucc K); [rewrite <- bounded_fiber_shift; mhyp |mhyp].
    + eapply bounded_fiber_intro with
        (p := rename_formula (weak (@fsucc n)) p) (Y := fsucc Y).
      * rewrite <- bounded_fiber_shift; mhyp.
      * rewrite atom_insert; mhyp.
  - cbn [bounded_fiberF embed_bounded]; apply d_and; apply d_all; apply d_impl.
    + rewrite <- (atom_insert p).
      eapply fiber_member with (K := fsucc K); [rewrite <- fiber_shift; mhyp |mhyp].
    + apply d_impl; eapply fiber_intro with
        (p := rename_formula (weak (@fsucc n)) p) (Y := fsucc Y).
      * rewrite <- fiber_shift; mhyp.
      * rewrite atom_insert; apply d_and; mhyp.
Qed.

Definition bounded_selectedF {n} (p : Bounded.Formula (S n)) (Y Q c y : Fin n) :=
  Bounded.ex Q (Bounded.conj
    (bounded_fiberF (rename_formula (weak (@fsucc n)) p) (fsucc Y) v0)
    (Bounded.applicationF (fsucc c) v0 (fsucc y))).

Theorem bounded_selected_equivalent n p (Y Q c y : Fin n) :
  derives Z.BZC n nil
    (iffF (embed_bounded (bounded_selectedF p Y Q c y)) (selectedF p Y Q c y)).
Proof.
  apply d_and; apply d_impl.
  - assert (HS : derives Z.BZC n (embed_bounded (bounded_selectedF p Y Q c y) :: nil)
      (embed_bounded (bounded_selectedF p Y Q c y))) by mhyp.
    eapply d_exists_elim; [exact HS |]; rewrite selected_shift.
    eapply selected_intro with (K := v0).
    + eapply d_and_left; mhyp.
    + eapply d_apply.
      * eapply d_and_left; apply closed_in_context, bounded_fiber_equivalent.
      * eapply d_and_left; eapply d_and_right; mhyp.
    + eapply d_and_right; eapply d_and_right; mhyp.
  - assert (HS : derives Z.BZC n (selectedF p Y Q c y :: nil) (selectedF p Y Q c y)) by mhyp.
    eapply d_exists_elim; [exact HS |].
    apply exists_shift_intro.
    cbn [instantiate rename]; apply d_and; [eapply d_and_left; mhyp |].
    apply d_and.
    + eapply d_apply.
      * eapply d_and_right; apply closed_in_context, bounded_fiber_equivalent.
      * eapply d_and_left; eapply d_and_right; mhyp.
    + eapply d_and_right; eapply d_and_right; mhyp.
Qed.

Definition bounded_selected_existsF {n} (p : Bounded.Formula (S n)) (Y Q c : Fin n) :=
  ex (embed_bounded (bounded_selectedF (rename_formula (weak (@fsucc n)) p)
    (fsucc Y) (fsucc Q) (fsucc c) v0)).

Theorem bounded_selected_total n p (Y Q N c : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q Y)
    (impl (nonempty_subsetsF N Q) (impl (Z.choiceFunctionF N c)
      (impl (ex (conj (member v0 (fsucc Y)) (embed_bounded p)))
        (bounded_selected_existsF p Y Q c))))).
Proof.
  apply d_impl, d_impl, d_impl, d_impl.
  assert (HS : derives Z.BZC n
    (ex (conj (member v0 (fsucc Y)) (embed_bounded p)) ::
      Z.choiceFunctionF N c :: nonempty_subsetsF N Q :: Z.powerF Q Y :: nil)
    (selected_existsF p Y Q c)).
  { eapply d_apply.
    - eapply d_apply.
      + eapply d_apply.
        * eapply d_apply; [apply closed_in_context, selected_total |mhyp].
        * mhyp.
      + mhyp.
    - mhyp. }
  eapply d_exists_elim; [exact HS |].
  unfold bounded_selected_existsF; apply exists_shift_intro.
  eapply d_apply; [eapply d_and_right; apply closed_in_context, bounded_selected_equivalent |mhyp].
Qed.

Theorem bounded_selected_value n p (Y Q N c y : Fin n) :
  derives Z.BZC n nil (impl (Z.choiceFunctionF N c)
    (impl (embed_bounded (bounded_selectedF p Y Q c y))
      (conj (member y Y) (atomF p y)))).
Proof.
  apply d_impl, d_impl; eapply d_apply.
  - eapply d_apply; [apply closed_in_context, selected_value |mhyp].
  - eapply d_apply; [eapply d_and_left; apply closed_in_context, bounded_selected_equivalent |mhyp].
Qed.

Theorem bounded_selected_unique n p (Y Q N c y z : Fin n) :
  derives Z.BZC n nil (impl (Z.choiceFunctionF N c)
    (impl (embed_bounded (bounded_selectedF p Y Q c y))
      (impl (embed_bounded (bounded_selectedF p Y Q c z)) (equal y z)))).
Proof.
  apply d_impl, d_impl, d_impl; eapply d_apply.
  - eapply d_apply.
    + eapply d_apply; [apply closed_in_context, selected_unique |mhyp].
    + eapply d_apply; [eapply d_and_left; apply closed_in_context, bounded_selected_equivalent |mhyp].
  - eapply d_apply; [eapply d_and_left; apply closed_in_context, bounded_selected_equivalent |mhyp].
Qed.

Definition selection_lawsF {n} (p : Bounded.Formula (S n)) (Y Q c : Fin n) :=
  let p1 := rename_formula (weak (@fsucc n)) p in
  let p2 := rename_formula (weak (@fsucc (S n))) p1 in
  conj
    (impl (ex (conj (member v0 (fsucc Y)) (embed_bounded p)))
      (bounded_selected_existsF p Y Q c))
    (conj
      (all (impl (embed_bounded (bounded_selectedF p1 (fsucc Y) (fsucc Q) (fsucc c) v0))
        (conj (member v0 (fsucc Y)) (embed_bounded p))))
      (all (all (impl
        (embed_bounded (bounded_selectedF p2 (fsucc (fsucc Y))
          (fsucc (fsucc Q)) (fsucc (fsucc c)) v1))
        (impl (embed_bounded (bounded_selectedF p2 (fsucc (fsucc Y))
          (fsucc (fsucc Q)) (fsucc (fsucc c)) v0)) (equal v1 v0)))))).

Theorem bounded_selection_laws n p (Y Q N c : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q Y) (impl (nonempty_subsetsF N Q)
    (impl (Z.choiceFunctionF N c) (selection_lawsF p Y Q c)))).
Proof.
  apply d_impl, d_impl, d_impl; unfold selection_lawsF; apply d_and.
  - eapply d_apply.
    + eapply d_apply.
      * eapply d_apply; [apply closed_in_context, bounded_selected_total |mhyp].
      * mhyp.
    + mhyp.
  - apply d_and.
    + apply d_all; rewrite <- (atom_insert p).
      eapply d_apply.
      * apply closed_in_context, (bounded_selected_value (S n)
          (rename_formula (weak (@fsucc n)) p)
          (fsucc Y) (fsucc Q) (fsucc N) (fsucc c) v0).
      * mhyp.
    + apply d_all, d_all.
      eapply d_apply.
      * apply closed_in_context, (bounded_selected_unique (S (S n))
          (rename_formula (weak (@fsucc (S n))) (rename_formula (weak (@fsucc n)) p))
          (fsucc (fsucc Y)) (fsucc (fsucc Q)) (fsucc (fsucc N)) (fsucc (fsucc c)) v1 v0).
      * mhyp.
Qed.

(** This is the literal bounded-Separation instance for the selected output
    set. The graph collection and its original ordered-pair/application
    bridges are separate remaining material obligations. *)
Theorem bounded_selected_subset_exists n p (Y Q c : Fin n) :
  derives Z.BZC n nil (bounded_separation Y
    (bounded_selectedF (rename_formula (weak (@fsucc n)) p)
      (fsucc Y) (fsucc Q) (fsucc c) v0)).
Proof. apply d_axiom, Z.bzc_zermelo, Z.bz_separation. Qed.

Print Assumptions nonempty_subsets_have_choice.
Print Assumptions nonempty_subsets_exist.
Print Assumptions bounded_subset_selector_exists.
Print Assumptions fiber_extensionality.
Print Assumptions bounded_fiber_exists.
Print Assumptions selected_value.
Print Assumptions selected_unique.
Print Assumptions selected_total.
Print Assumptions bounded_fiber_equivalent.
Print Assumptions bounded_selected_equivalent.
Print Assumptions bounded_selected_total.
Print Assumptions bounded_selected_value.
Print Assumptions bounded_selected_unique.
Print Assumptions bounded_selection_laws.
Print Assumptions bounded_selected_subset_exists.
End MaterialBoundedSelection.
