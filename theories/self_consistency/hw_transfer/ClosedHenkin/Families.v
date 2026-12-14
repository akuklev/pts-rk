(** Which truth sets must be decided by an interpretation that reads membership
    coordinatewise from the cumulative finite models? Three bounded families
    suffice to test one binary decision. The model's equality is arbitrary. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories HSetoidSemantics.
From AppendixA Require FiniteModel FiniteCodes.

Definition stage k := S (S k).
Definition family := forall k, FiniteModel.element (stage k).
Definition empty : family := fun k => FiniteModel.box (stage k) 0.
Definition chosen (s : nat -> bool) : family :=
  fun k => FiniteModel.box (stage k) (if s k then 1 else 0).
Definition single (s : nat -> bool) : family :=
  fun k => FiniteModel.box (stage k) (if s k then 2 else 1).

Local Lemma small k i : i <= 2 ->
  FiniteModel.val _ (FiniteModel.box (stage k) i) = i.
Proof.
  intro bound. apply FiniteModel.unbox.
  assert (4 <= FiniteCodes.tower (S (stage k))).
  { change (FiniteCodes.tower 3 <= FiniteCodes.tower (S (stage k))).
    apply FiniteCodes.tower_mono. unfold stage; lia. }
  lia.
Qed.

Definition truth_lift (F : (nat -> Prop) -> Prop) (x y : family) :=
  F (fun k => FiniteModel.inc _ (x k) (y k)).
Definition quotient F (E : family -> family -> Prop) : h_setoid_structure :=
  {| hs_carrier := family; hs_equality := E; hs_membership := truth_lift F;
     hs_hierarchy := fun x k => FiniteModel.level _ (x k); hs_default := empty |}.

Section Decision.
Variable F : (nat -> Prop) -> Prop.
Hypothesis up : forall (p q : nat -> Prop), (forall i, p i -> q i) -> F p -> F q.
Hypothesis top : F (fun _ => True).
Variable s : nat -> bool.
Local Abbreviation mem := (truth_lift F).
Hypothesis no_yes : ~ F (fun k => s k = true).
Hypothesis no_no : ~ F (fun k => s k = false).

Local Lemma neither_column x : ~ mem x (chosen s) /\ ~ mem x empty.
Proof.
  split; unfold truth_lift; intro hits; apply no_yes; refine (up _ _ _ hits).
  - intros k hit; unfold FiniteModel.inc, chosen in hit.
    destruct (s k); [reflexivity|]. rewrite small in hit by lia.
    apply FiniteCodes.member_smaller in hit; lia.
  - intros k hit; unfold FiniteModel.inc, empty in hit; rewrite small in hit by lia.
    apply FiniteCodes.member_smaller in hit; lia.
Qed.
Local Lemma distinguish : mem (chosen s) (single s) /\ ~ mem empty (single s).
Proof.
  split.
  - unfold truth_lift. eapply up; [|exact top].
    intros k _. unfold FiniteModel.inc, chosen, single.
    destruct (s k); rewrite !small by lia; reflexivity.
  - unfold truth_lift. intro hits. apply no_no; eapply up; [|exact hits].
    intros k hit; unfold FiniteModel.inc, empty, single in hit.
    destruct (s k); [|reflexivity]; rewrite !small in hit by lia. discriminate hit.
Qed.

(** Even choosing equality after choosing the lifted membership cannot repair
    extensionality, reflexivity and the original binary relation congruence. *)
Theorem no_equality_repair E : ~ hs_model (quotient F E).
Proof.
  intro model.
  pose (rho := fun i : nat => match i with 0 => chosen s | 1 => empty | _ => single s end).
  pose proof (model (LEqRefl (Var 2)) _ eq_refl rho) as refl.
  pose proof (model (LRel2 0 (Var 0) (Var 1) (Var 2) (Var 2)) _ eq_refl rho) as transport.
  pose proof (model (HExt (Var 0) (Var 1)) _ eq_refl rho) as ext.
  change (E (single s) (single s)) in refl.
  change (E (chosen s) empty -> E (single s) (single s) ->
    ~ ((mem (chosen s) (single s) -> mem empty (single s)) ->
       ~ (mem empty (single s) -> mem (chosen s) (single s)))) in transport.
  change (~ ((E (chosen s) empty ->
    forall x, ~ ((mem x (chosen s) -> mem x empty) -> ~ (mem x empty -> mem x (chosen s)))) ->
    ~ ((forall x, ~ ((mem x (chosen s) -> mem x empty) -> ~ (mem x empty -> mem x (chosen s)))) ->
       E (chosen s) empty))) in ext.
  destruct distinguish as [yes no].
  assert (different : ~ E (chosen s) empty).
  { intro same. specialize (transport same refl). tauto. }
  apply ext. intros _ collapse. apply different, collapse.
  intro x; destruct (neither_column x); tauto.
Qed.
End Decision.

Definition eventually (p : nat -> Prop) := exists k, forall n, k <= n -> p n.
Fixpoint flip k : bool := match k with 0 => true | S j => negb (flip j) end.
Lemma flip_never_settles b : ~ eventually (fun k => flip k = b).
Proof.
  intros [k stable]. pose proof (stable k (Nat.le_refl k)) as at_k.
  pose proof (stable (S k) (Nat.le_succ_diag_r k)) as after.
  cbn [flip] in after. rewrite at_k in after; destruct b; discriminate.
Qed.

Theorem eventual_families_fail E : ~ hs_model (quotient eventually E).
Proof.
  refine (no_equality_repair eventually _ _ flip (flip_never_settles true) (flip_never_settles false) E).
  - intros p q map [k all]; exists k; intros n ge; apply map, all, ge.
  - exists 0; auto.
Qed.
Print Assumptions no_equality_repair.
Print Assumptions eventual_families_fail.
