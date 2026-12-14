From Stdlib Require Import PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk.Cumulative Require Export Observation.
From PTSrk.Cumulative Require Import Canonicity Heads.

(** Polynomials over the naturals in Horner form, with explicit sums. *)
Inductive poly :=
| constant (c : nat)
| plusP (a b : poly)
| scale (a : poly).

Fixpoint eval (p : poly) (k : nat) :=
  match p with
  | constant c => c
  | plusP a b => eval a k + eval b k
  | scale a => k * eval a k
  end.

(** At most one local source can contribute, and it contributes once. *)
Record offset n := offset_of { base : option (Fin n); amount : poly }.
Arguments offset_of {_} _ _.
Arguments base {_} _.
Arguments amount {_} _.
Definition zero {n} : offset n := offset_of None (constant 0).
Definition project {n} (x : Fin n) := offset_of (Some x) (constant 0).
Definition readout {n} (a : offset n) k (d : Fin n -> nat) :=
  match base a with None => 0 | Some x => d x end + eval (amount a) k.

Definition fixed {n} (a : offset n) : offset (S n) :=
  offset_of (option_map fsucc (base a)) (amount a).
Definition ignore_arg {n} (f : offset (S n)) : offset n :=
  offset_of
    (match base f with
     | None => None
     | Some x => fin_match None (@Some (Fin n)) x end)
    (amount f).
Definition apply_to {n} (f : offset (S n)) (a : offset n) : offset n :=
  match base f with
  | None => offset_of None (amount f)
  | Some x => fin_match (offset_of (base a) (plusP (amount a) (amount f)))
                          (fun i => offset_of (Some i) (amount f)) x
  end.
Definition repeat_effect {n} (f : offset (S n)) : offset (S n) :=
  match base f with
  | None => f
  | Some x => fin_match (offset_of (Some fzero) (scale (amount f))) (fun _ => f) x
  end.

Lemma read_fixed {n} (a : offset n) k d x :
  readout (fixed a) k (fin_match x d) = readout a k d.
Proof. unfold fixed, readout. destruct (base a); reflexivity. Qed.

Lemma read_ignore {n} (f : offset (S n)) k d :
  readout (ignore_arg f) k d = readout f k (fin_match 0 d).
Proof.
  unfold readout, ignore_arg. destruct (base f) as [x |]; [|reflexivity].
  dependent elimination x; reflexivity.
Qed.

Lemma read_apply {n} (f : offset (S n)) (a : offset n) k d :
  readout (apply_to f a) k d = readout f k (fin_match (readout a k d) d).
Proof.
  unfold readout, apply_to. destruct (base f) as [x |]; [|reflexivity].
  dependent elimination x; [cbn; lia | reflexivity].
Qed.

Lemma read_repeat {n} (f : offset (S n)) (d : Fin n -> nat) k x :
  0 < k -> readout (repeat_effect f) k (fin_match x d) =
    Nat.iter k (fun y => readout f k (fin_match y d)) x.
Proof.
  intro pos. destruct f as [src p]. unfold readout, repeat_effect. cbn [base amount]. destruct src as [y |].
  - dependent elimination y as [fzero | fsucc y].
    + change (x + k * eval p k =
              Nat.iter k (fun y => y + eval p k) x).
      generalize (eval p k). intros a. clear pos. induction k as [|k ih]; [cbn; lia |].
      change (x + S k * a = Nat.iter k (fun y => y + a) x + a). lia.
    + destruct k; [lia | reflexivity].
  - destruct k; [lia | reflexivity].
Qed.

(** The input literal iterates [m] times. Its multiplicity is visible in
    the polynomial only when its index i equals the observation index j. *)
Definition clock i j m := if Nat.eqb i j then m else 0.

Module BySort (Law : SortLaw).
Module Obs := Observation.BySort Law.
Import Obs Obs.View Obs.View.Spec.
Local Existing Instance cumulative.
Local Existing Instance cumulative_total.

Definition acts j (A f : obj) (effect : nat -> nat) :=
  forall u x, extended (probe j) u A -> tracks j A u x ->
    tracks j A (f $ u) (effect x).

Lemma act_iter j A g effect a x m :
  extended (probe j) g (endo A) -> acts j A g effect ->
  extended (probe j) a A -> tracks j A a x ->
  extended (probe j) (times m g a) A /\
  tracks j A (times m g a) (Nat.iter m effect x).
Proof.
  intros tg hg ta ha. induction m as [|m [tm hm]]; [auto |].
  split; [eapply (@times_typed cumulative); eassumption | apply hg; assumption].
Qed.

Lemma numeral_step {n} i j m A g (f : offset (S n)) d :
  i <= j -> (0 < m \/ i < j) -> extended (probe j) A (𝓤 i) ->
  extended (probe j) g (endo A) ->
  acts j A g (fun x => readout f (clock i j m) (fin_match x d)) ->
  acts j A (literal i m $ A $ g)
    (fun x => readout (repeat_effect f) (clock i j m) (fin_match x d)).
Proof.
  intros ij pos hA tg ag a x ta ha. destruct (Nat.eq_dec i j) as [e | ne].
  - unfold clock in *. rewrite (proj2 (Nat.eqb_eq _ _) e) in *.
    rewrite read_repeat by lia.
    destruct (act_iter _ _ _ _ _ _ m tg ag ta ha) as [_ h].
    eapply tracks_conv; [exact h | reflexivity |].
    symmetry. apply def_equiv_prop. exists (times m g a).
    split; [apply literal_iterates | constructor].
  - eapply invisible with (r:=i); [lia | exists A; split; [reflexivity | assumption]].
Qed.

Lemma tracks_app j T t d A B u :
  tracks j T t d -> T =ᵝ Π A B -> extended (probe j) u A ->
  tracks j (B ◁ u) (t $ u) d.
Proof. intros h a b w test. apply h. eapply more; eassumption. Qed.

Lemma fixed_act j T t d A :
  tracks j T t d -> T =ᵝ endo A -> acts j A t (fun _ => d).
Proof.
  intros h e u x hu _. pose proof (tracks_app _ _ _ _ _ _ _ h e hu) as result.
  rewrite shift_plug in result. exact result.
Qed.

Lemma act_retype j A f B g effect :
  acts j A f effect -> A =ᵝ B -> f =ᵝ g ->
  (exists r, extended (probe j) A (𝓤 r)) -> acts j B g effect.
Proof.
  intros h e q [r hA] u x hu hx. symmetry in e.
  eapply tracks_conv with (T:=A) (t:=f $ u).
  - apply h; [eapply typ_conv; eassumption | eapply tracks_conv; [exact hx | exact e | reflexivity]].
  - symmetry; assumption.
  - apply app_congr; assumption.
Qed.

Lemma ignored_endo j A : small j (endo A) ->
  forall t d, tracks j (endo A) t d.
Proof.
  intros [r [rj rv]] t d w h.
  destruct (proj1 (product_ranks j A (shift A) r rv)) as [a [lt av]].
  inversion h; subst.
  - exfalso. eapply variable_not_product. symmetry. eassumption.
  - destruct (equiv_Π_inversion _ _ _ _ H) as [_ e].
    apply (replace_equiv (fin_match u (fun i => var i))) in e.
    change (shift A ◁ u =ᵝ B ◁ u) in e. rewrite shift_plug in e.
    exact (tracks_conv _ _ _ _ _ _ (invisible j A a ltac:(lia) av (t $ u) d)
              e (rtc_refl _ _) w H1).
Qed.
End BySort.

Include BySort GroundOnly.
