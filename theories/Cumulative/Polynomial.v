From Stdlib Require Import PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk.PTS Require Import SN.
From PTSrk.Cumulative Require Export Effects.
From PTSrk.Cumulative Require Import Normalization Heads Canonicity.

Module BySort (Law : SortLaw).
Module Effect := Effects.BySort Law.
Module Norm := Normalization.BySort Law.
Import Effect Effect.Count Effect.Count.Obs Effect.Count.Obs.View.Spec.
Local Existing Instance cumulative.
Local Existing Instance cumulative_total.

Inductive role := local | successor | argument.

Definition origin {n} (x : Fin n) (r : role) : plan n :=
  match r with
  | local => value (project x)
  | successor => mapping (offset_of (Some fzero) (constant 1))
  | argument => input
  end.

Section LogicalRelation.
Variables i j : nat.
Hypothesis le : i <= j.

Record sample {n} (G : Ctx nat n) (labels : Fin n -> role) m
              (d : Fin n -> nat) (r : Fin n -> obj) : Prop := {
  admissible : 0 < m \/ i < j;
  typed : fits G (probe j) r;
  meaning : forall x,
    match labels x with
    | local => tracks j (replace r (G !! x)) (r x) (d x)
    | successor => replace r (G !! x) =ᵝ endo X /\ r x =ᵝ next
    | argument => replace r (G !! x) =ᵝ numeral_type i /\ r x =ᵝ literal i m
    end
}.

Lemma push_sample {n} (G : Ctx nat n) labels m d r A u x :
  sample G labels m d r -> extended (probe j) u (replace r A) ->
  tracks j (replace r A) u x ->
  sample (G & A) (fin_match local labels) m (fin_match x d) (fin_match u r).
Proof.
  intros [pos good means] hu hx. constructor; [exact pos | |].
  - intro y. dependent elimination y as [fzero | fsucc y].
    + change (extended (probe j) u (replace (fin_match u r) (shift A))).
      unfold shift. rewrite replace_rename. exact hu.
    + change (extended (probe j) (r y) (replace (fin_match u r) (shift (G !! y)))).
      unfold shift. rewrite replace_rename. exact (good y).
  - intro y. dependent elimination y as [fzero | fsucc y].
    + change (tracks j (replace (fin_match u r) (shift A)) u x).
      unfold shift. rewrite replace_rename. exact hx.
    + cbn [index ctx_pred fin_match]. unfold shift. rewrite replace_rename. exact (means y).
Qed.

Lemma variable {n} (G : Ctx nat n) labels m d r x T :
  sample G labels m d r -> T =ᵝ (G !! x) ->
  explains i j m d (r x) (replace r T) (origin x (labels x)).
Proof.
  intros [_ _ means] e. pose proof (replace_equiv r _ _ e) as q.
  specialize (means x). destruct (labels x); cbn [origin explains].
  - unfold readout, project. cbn. rewrite Nat.add_0_r.
    eapply tracks_conv; [exact means | symmetry; exact q | reflexivity].
  - destruct means as [a b]. exists X, j. split; [lia |]. split.
    + exact (@typ_var nat cumulative _ (probe j) (fsucc (fsucc fzero))).
    + split; [eapply chain; eassumption |].
      intros u y hu hy. change (tracks j X (r x $ u) (y+1)).
      rewrite Nat.add_1_r. apply rigid_track; [reflexivity |].
      transitivity (next $ u); [apply app_congr; exact b |].
      change (next $ u =ᵝ next $ count y). cong_simple.
      apply hy. apply done. reflexivity.
  - destruct means as [a b]. split; [eapply chain; eassumption | exact b].
Qed.

Definition neutral_case n (t : Term nat n) :=
  forall G T (labels : Fin n -> role), @wf nat cumulative _ G ->
    extended G t T -> exists p,
    forall m d r, sample G labels m d r ->
      explains i j m d (replace r t) (replace r T) p.

Definition general_case n (t : Term nat n) :=
  forall G T (labels : Fin n -> role), @wf nat cumulative _ G ->
    extended G t T -> exists p,
    forall m d r, sample G labels m d r ->
      predicts j (clock i j m) d (replace r t) (replace r T) p.

(** A single induction handles the neutral spine and its arguments.
    Weak-head expansion uses subject reduction and stability of the
    observation under beta conversion. *)
Lemma analyze {n} (t : Term nat n) : SN t -> general_case n t.
Proof.
  intros h. apply sn_whr_snx with (P:=neutral_case)
    (P0:=general_case) (P1:=fun _ _ _ => True); try exact I; try assumption.
  - intros n0 s G T labels w ht.
    destruct (𝓤_inversion cumulative _ _ ht) as [l [_ e]].
    exists (value zero). intros m d r sample0.
    eapply sort_track. exact (replace_equiv r _ _ e).
  - intros n0 A B _ _ _ _ G T labels w ht.
    destruct (Π_inversion cumulative _ _ _ ht) as [a [b [l [_ [_ [_ e]]]]]].
    exists (value zero). intros m d r sample0.
    eapply sort_track. exact (replace_equiv r _ _ e).
  - intros n0 x G T labels w ht. exists (origin x (labels x)).
    intros m d r s. apply (variable G labels); [assumption |].
    exact (var_inversion cumulative _ _ ht).
  - intros n0 f u _ ihf _ ihu G T labels w ht.
    destruct (app_inversion cumulative _ _ _ ht) as [A [B [tf [tu e]]]].
    destruct (ihf G (Π A B) labels w tf) as [p hp].
    destruct (ihu G A labels w tu) as [a ha].
    exists (advance p a). intros m d r s.
    pose proof (replace_equiv r _ _ e) as q. rewrite replace_subst in q.
    eapply explains_apply; [exact le | exact (admissible _ _ _ _ _ s)
      | exact (instance_type G _ _ tu _ _ r (typed _ _ _ _ _ s))
      | exact q | exact (hp m d r s) | exact (ha m d r s)].
  - intros n0 u _ ih G T labels w ht.
    destruct (ih G T labels w ht) as [p hp].
    exists (predict p). intros m d r s. eapply explains_predicts. apply hp, s.
  - intros n0 A b _ _ _ ih G T labels w ht.
    destruct (λ_inversion cumulative _ _ _ ht) as [l [B [ta [tb e]]]].
    destruct (ih (G & A) B (fin_match local labels) (wf_cons l w ta) tb) as [p hp].
    exists (abstract_result p). intros m d r s.
    eapply predicts_conv; [|reflexivity |symmetry; exact (replace_equiv r _ _ e)].
    eapply predicts_lambda; [exact (instance_type _ _ _ ta _ _ r (typed _ _ _ _ _ s)) |].
    intros u x hu hx. rewrite !plug. exact (hp _ _ _ (push_sample _ _ _ _ _ A u x s hu hx)).
  - intros n0 u v step _ _ ih G T labels w ht.
    pose proof (reduction_weakening _ _ step) as uv.
    destruct (ih G T labels w
      (@subject_reduction nat _ _ cumulative cumulative_total _ _ _ ht w uv)) as [p hp].
    exists p. intros m d r s. eapply predicts_conv; [exact (hp m d r s)
      | symmetry; apply eq_in, replace_step, uv | reflexivity].
  - intros. exact I.
  - intros. exact I.
Qed.
End LogicalRelation.

Definition roles : Fin 4 -> role :=
  fin_match argument (fin_match local (fin_match successor (fun _ => local))).
Definition subst_input i m : Fin 4 -> obj := fin_match (literal i m) (fun x => var x).
Definition open_program (f : Term nat 0) : Term nat 4 :=
  shift (shift (shift (shift f))) $ var fzero $ shift X $ shift next $ shift seed.

Lemma initial_sample i j m : 0 < m \/ i < j ->
  sample i j (probe j & numeral_type i) roles m (fun _ => 0) (subst_input i m).
Proof.
  intro pos. constructor; [assumption | |].
  - intro x. dependent elimination x as [fzero | fsucc x].
    + exact (embed _ _ _ (literal_typed (probe j) i m)).
    + change (extended (probe j) (var x)
        (replace (subst_input i m) (shift (probe j !! x)))).
      unfold shift. rewrite replace_rename.
      change (extended (probe j) (var x) (replace (fun x => var x) (probe j !! x))).
      rewrite replace_var. apply typ_var.
  - intro x. dependent elimination x as [fzero | fsucc x].
    + split; reflexivity.
    + dependent elimination x as [fzero | fsucc x].
      * apply rigid_track; reflexivity.
      * dependent elimination x as [fzero | fsucc x].
        -- split; reflexivity.
        -- dependent elimination x as [fzero | fsucc x];
             [apply (sort_track j (𝓤 j) X 0 j); reflexivity | dependent elimination x].
Qed.

Definition transform i j : Term nat 0 := arrow (numeral_type i) (numeral_type j).

Lemma open_typed i j f : extended ε f (transform i j) ->
  extended (probe j & numeral_type i) (open_program f) (shift X).
Proof.
  intro h.
  pose proof (@weakening nat _ _ cumulative _ _ (𝓤 j) h) as a.
  pose proof (@weakening nat _ _ cumulative _ _ (endo (var fzero)) a) as b.
  pose proof (@weakening nat _ _ cumulative _ _ (var (fsucc fzero)) b) as c.
  pose proof (@weakening nat _ _ cumulative _ _ (numeral_type i) c) as d.
  pose (G := probe j & numeral_type i).
  pose proof (@typ_app nat cumulative _ G _ (shift (numeral_type j))
    _ (numeral_type i) d (@typ_var nat cumulative _ G fzero)) as e.
  pose proof (@typ_app nat cumulative _ G _ (church_family (var fzero))
    _ (𝓤 j) e (@typ_var nat cumulative _ G (fsucc (fsucc (fsucc fzero))))) as q.
  pose proof (@typ_app nat cumulative _ G _ (shift (endo (shift X)))
    _ (endo (shift X)) q (@typ_var nat cumulative _ G (fsucc (fsucc fzero)))) as r.
  exact (@typ_app nat cumulative _ G _ (shift (shift X)) _ (shift X)
    r (@typ_var nat cumulative _ G (fsucc fzero))).
Qed.

Definition closed_into_probe (x : Fin 0) : obj := match x with end.

Lemma open_instance i m f : replace (subst_input i m) (open_program f) =
  replace closed_into_probe f $ literal i m $ X $ next $ seed.
Proof.
  unfold open_program, shift. cbn [replace].
  rewrite !replace_rename. do 4 f_equal. apply replace_ext. intro x. dependent elimination x.
Qed.

Lemma closed_literal j m :
  replace closed_into_probe (literal j m) = literal j m.
Proof. unfold literal. cbn [replace]. rewrite replace_times. reflexivity. Qed.

Theorem count_program i j f : i <= j -> extended ε f (transform i j) ->
  exists p, forall m, 0 < m \/ i < j ->
    replace closed_into_probe f $ literal i m $ X $ next $ seed =ᵝ
      count (eval p (clock i j m)).
Proof.
  intros ij hf. pose proof (open_typed _ _ _ hf) as h.
  pose proof (wf_cons (S (S i)) (probe_wf j)
    (embed _ _ _ (numeral_formed (probe j) i))) as w.
  destruct (analyze i j ij _ (Norm.main_lemma _ _ _ w h) _ _ roles w h) as [p hp].
  exists (amount (fst p)). intros m pos.
  destruct (hp _ _ _ (initial_sample i j m pos)) as [hv _].
  rewrite open_instance in hv.
  assert (low : small j X).
  { eapply known_small with (r:=j); [lia |].
    exact (@typ_var nat cumulative _ (probe j) (fsucc (fsucc fzero))). }
  specialize (hv low _ (done _ _ _ (rtc_refl _ _))).
  unfold readout in hv. destruct (base (fst p)); exact hv.
Qed.

Lemma count_unique a b : count a =ᵝ count b -> a = b.
Proof.
  revert b. induction a; intros [|b] e; try reflexivity.
  - exfalso. apply def_equiv_prop in e as [w [x y]]. apply var_reduct in x as ->.
    apply var_app_path in y as [u [bad _]]. discriminate.
  - exfalso. apply def_equiv_prop in e as [w [x y]]. apply var_reduct in y as ->.
    apply var_app_path in x as [u [bad _]]. discriminate.
  - f_equal. apply IHa. eapply var_app_inj. exact e.
Qed.

Definition computes i j (f : Term nat 0) (h : nat -> nat) :=
  forall m, f $ literal i m =ᵝ literal j (h m).

Theorem polynomial_bound i j f h : i <= j -> extended ε f (transform i j) ->
  computes i j f h -> exists p, forall m, 0 < m \/ i < j -> h m = eval p (clock i j m).
Proof.
  intros ij tf runs. destruct (count_program i j f ij tf) as [p hp].
  exists p. intros m pos. apply count_unique.
  pose proof (replace_equiv closed_into_probe _ _ (runs m)) as e.
  cbn [replace] in e. rewrite !closed_literal in e.
  eapply chain; [|exact (hp m pos)]. symmetry.
  transitivity (literal j (h m) $ X $ next $ seed).
  - apply app_congr, app_congr, app_congr. exact e.
  - apply def_equiv_prop. exists (count (h m)).
    split; [apply literal_iterates | constructor].
Qed.
End BySort.

Include BySort GroundOnly.
Module Unrestricted := BySort AllSorts.

Print Assumptions count_program.
Print Assumptions polynomial_bound.
