(** Derived proof rules for the existing independent material calculus.
    Every result below constructs MaterialSetTheory.derives; no semantic
    completeness principle or additional deduction rule is assumed. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory BoundedFormulas BoundedFormulaTransport.

Module MaterialLogic.
Import MaterialSetTheory.MaterialSetTheory.

Lemma rename_ext {n} (p : Formula n) : forall m (f g : Fin n -> Fin m),
  (forall i, f i = g i) -> rename f p = rename g p.
Proof.
  induction p; intros m f g E; cbn [rename].
  - rewrite (E x), (E y); reflexivity.
  - rewrite (E x), (E y); reflexivity.
  - reflexivity.
  - rewrite (IHp1 m f g E), (IHp2 m f g E); reflexivity.
  - rewrite (IHp1 m f g E), (IHp2 m f g E); reflexivity.
  - rewrite (IHp1 m f g E), (IHp2 m f g E); reflexivity.
  - f_equal; apply IHp; intro i; dependent elimination i as [fzero |fsucc j]; [reflexivity |].
    change (fsucc (f j) = fsucc (g j)); f_equal; apply E.
  - f_equal; apply IHp; intro i; dependent elimination i as [fzero |fsucc j]; [reflexivity |].
    change (fsucc (f j) = fsucc (g j)); f_equal; apply E.
Qed.
Lemma rename_id {n} (p : Formula n) : rename (fun i => i) p = p.
Proof.
  induction p; cbn [rename]; try (f_equal; auto; fail).
  - f_equal; rewrite <- IHp at 2; apply rename_ext; intro i; dependent elimination i; reflexivity.
  - f_equal; rewrite <- IHp at 2; apply rename_ext; intro i; dependent elimination i; reflexivity.
Qed.
Lemma rename_comp {n} (p : Formula n) : forall m k (f : Fin n -> Fin m) (g : Fin m -> Fin k),
  rename g (rename f p) = rename (fun i => g (f i)) p.
Proof.
  induction p; intros m k f g; cbn [rename]; try (f_equal; auto; fail).
  - f_equal; rewrite IHp; apply rename_ext; intro i; dependent elimination i; reflexivity.
  - f_equal; rewrite IHp; apply rename_ext; intro i; dependent elimination i; reflexivity.
Qed.
Lemma instantiate_shift {n} (p : Formula n) x : instantiate (shift p) x = p.
Proof.
  unfold instantiate, shift; rewrite rename_comp; transitivity (rename (fun i => i) p);
    [apply rename_ext; intro i; reflexivity |apply rename_id].
Qed.
Lemma instantiate_lift {n m} (p : Formula (S n)) (f : Fin n -> Fin m) x :
  instantiate (rename (weak f) p) x =
  rename (fin_match x f) p.
Proof.
  unfold instantiate; rewrite rename_comp; apply rename_ext; intro i;
    dependent elimination i; reflexivity.
Qed.
Lemma instantiate_rename {n m} (p : Formula (S n)) (f : Fin n -> Fin m) x :
  rename f (instantiate p x) = instantiate (rename (weak f) p) (f x).
Proof.
  unfold instantiate; rewrite !rename_comp; apply rename_ext; intro i;
    dependent elimination i; reflexivity.
Qed.
Lemma instantiate_insert {n} (p : Formula (S n)) :
  instantiate (rename (weak (@fsucc n)) p) fzero = p.
Proof.
  rewrite instantiate_lift; transitivity (rename (fun i => i) p);
    [apply rename_ext; intro i; dependent elimination i; reflexivity |apply rename_id].
Qed.

Lemma embed_rename {n} (p : Bounded.Formula n) : forall m (f : Fin n -> Fin m),
  embed_bounded (rename_formula f p) = rename f (embed_bounded p).
Proof.
  induction p; intros m f; cbn [rename_formula embed_bounded rename];
    f_equal; auto; f_equal; auto.
Qed.

Lemma bounded_rename_ext {n} (p : Bounded.Formula n) : forall m (f g : Fin n -> Fin m),
  (forall i, f i = g i) -> rename_formula f p = rename_formula g p.
Proof.
  induction p; intros m f g E; cbn [rename_formula].
  - rewrite (E x), (E y); reflexivity.
  - rewrite (E x), (E y); reflexivity.
  - reflexivity.
  - rewrite (IHp1 m f g E), (IHp2 m f g E); reflexivity.
  - rewrite (IHp1 m f g E), (IHp2 m f g E); reflexivity.
  - rewrite (IHp1 m f g E), (IHp2 m f g E); reflexivity.
  - rewrite E; f_equal; apply IHp; intro i;
      dependent elimination i as [fzero |fsucc j]; [reflexivity |].
    change (fsucc (f j) = fsucc (g j)); f_equal; apply E.
  - rewrite E; f_equal; apply IHp; intro i;
      dependent elimination i as [fzero |fsucc j]; [reflexivity |].
    change (fsucc (f j) = fsucc (g j)); f_equal; apply E.
Qed.
Lemma bounded_rename_comp {n} (p : Bounded.Formula n) :
  forall m k (f : Fin n -> Fin m) (g : Fin m -> Fin k),
  rename_formula g (rename_formula f p) = rename_formula (fun i => g (f i)) p.
Proof.
  induction p; intros m k f g; cbn [rename_formula]; try (f_equal; auto; fail).
  - f_equal; rewrite IHp; apply bounded_rename_ext; intro i;
      dependent elimination i; reflexivity.
  - f_equal; rewrite IHp; apply bounded_rename_ext; intro i;
      dependent elimination i; reflexivity.
Qed.
Lemma bounded_rename_id {n} (p : Bounded.Formula n) :
  rename_formula (fun i => i) p = p.
Proof.
  induction p; cbn [rename_formula]; try (f_equal; auto; fail).
  - f_equal; rewrite <- IHp at 2; apply bounded_rename_ext; intro i;
      dependent elimination i; reflexivity.
  - f_equal; rewrite <- IHp at 2; apply bounded_rename_ext; intro i;
      dependent elimination i; reflexivity.
Qed.

Theorem weakening T n G p : derives T n G p -> forall D,
  (forall q, In q G -> In q D) -> derives T n D p.
Proof.
  intro HP; induction HP; intros D HD.
  - apply d_hyp, HD; assumption.
  - apply d_axiom; assumption.
  - eapply d_false; eauto.
  - apply d_and; auto.
  - eapply d_and_left; eauto.
  - eapply d_and_right; eauto.
  - apply d_or_left; auto.
  - apply d_or_right; auto.
  - eapply d_or_elim; [apply IHHP1; exact HD | |].
    + apply IHHP2; intros u [<-|Hu]; [left; reflexivity |right; apply HD; exact Hu].
    + apply IHHP3; intros u [<-|Hu]; [left; reflexivity |right; apply HD; exact Hu].
  - apply d_impl, IHHP; intros u [<-|Hu]; [left; reflexivity |right; apply HD; exact Hu].
  - eapply d_apply; eauto.
  - apply d_all, IHHP; intros u Hu; apply in_map_iff in Hu as [a [<- Ha]];
      apply in_map, HD; exact Ha.
  - eapply d_specialize; eauto.
  - eapply d_exists; eauto.
  - eapply d_exists_elim; [apply IHHP1; exact HD |apply IHHP2].
    intros u [<-|Hu]; [left; reflexivity |right].
    apply in_map_iff in Hu as [a [<- Ha]]; apply in_map, HD; exact Ha.
  - apply d_reflexivity.
  - eapply d_equality; eauto.
  - apply d_classical.
  - apply d_nonempty.
Qed.
Lemma add_hypothesis T n G p q : derives T n G p -> derives T n (cons q G) p.
Proof. intro HP; eapply weakening; [exact HP |intros z Hz; right; exact Hz]. Qed.
Lemma closed_in_context T n p : derives T n nil p -> forall G, derives T n G p.
Proof. intros HP G; eapply weakening; [exact HP |intros z H; inversion H]. Qed.
Lemma cut T n G p q : derives T n G p -> derives T n (cons p G) q -> derives T n G q.
Proof. intros HP HQ; eapply d_apply; [apply d_impl; exact HQ |exact HP]. Qed.

Lemma exists_shift_intro T n G (p : Formula (S n)) :
  derives T (S n) G p -> derives T (S n) G (shift (ex p)).
Proof.
  intro HP; apply (d_exists _ _ _ _ fzero).
  change (derives T (S n) G (instantiate (rename (weak (@fsucc n)) p) fzero)).
  rewrite instantiate_insert; exact HP.
Qed.

Lemma equality_symmetric T n G x y : derives T n G (equal x y) -> derives T n G (equal y x).
Proof.
  intro E; exact (d_equality T n G (equal fzero (fsucc x)) x y E (d_reflexivity T n G x)).
Qed.
Lemma equality_transitive T n G x y z :
  derives T n G (equal x y) -> derives T n G (equal y z) -> derives T n G (equal x z).
Proof.
  intros E F; exact (d_equality T n G (equal (fsucc x) fzero) y z F E).
Qed.
Lemma equality_transport T n G (p : Formula (S n)) x y :
  derives T n G (equal x y) -> derives T n G (instantiate p x) -> derives T n G (instantiate p y).
Proof. apply d_equality. Qed.

Print Assumptions rename_comp.
Print Assumptions embed_rename.
Print Assumptions weakening.
Print Assumptions equality_symmetric.
End MaterialLogic.
