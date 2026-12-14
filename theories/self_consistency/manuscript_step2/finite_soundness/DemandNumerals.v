(** Compile bounded predicate traces at standard assignments into actual EA
    deductions. Variables can be represented by provably equal EA terms. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticEquality
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticLogicalDeductions
  ArithmeticBoundedBlockSubstitution ArithmeticDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticEquality.ArithmeticEquality ArithmeticTreeCodes.ArithmeticTreeCodes.

Definition search (P : nat -> Prop) (d : forall i, {P i}+{~P i}) b :
  {x | x <= b /\ P x} + {forall i, i <= b -> ~ P i}.
Proof.
  induction b as [|b IH]; [destruct (d 0)|destruct (d (S b))].
  - left; exists 0; auto.
  - right; intros i Hi; replace i with 0 by lia; assumption.
  - left; exists (S b); auto.
  - destruct IH as [[x [Hx Px]]|absent].
    + left; exists x; split; [lia|exact Px].
    + right; intros i Hi; destruct (Nat.eq_dec i (S b)) as [->|N]; auto; apply absent; lia.
Defined.

Definition decide p : forall v, {holds v (embed p)}+{~holds v (embed p)}.
Proof.
  induction p; intro v; cbn [embed] in *.
  - destruct p; cbn [embed_atom holds]; first [apply Nat.eq_dec|apply le_dec].
  - right; cbn; tauto.
  - destruct (IHp1 v), (IHp2 v); cbn [holds]; (left+right); tauto.
  - destruct (IHp1 v), (IHp2 v); cbn [holds]; (left+right); tauto.
  - destruct (IHp1 v), (IHp2 v); cbn [holds]; (left+right); tauto.
  - set (P := fun x => holds (extend x v) (embed p)).
    assert (D : forall i,{~P i}+{~~P i}) by (intro i; destruct (IHp (extend i v)); unfold P; tauto).
    change ({forall x, x<=v n -> P x}+{~forall x,x<=v n -> P x}).
    destruct (search _ D (v n)) as [[x [H N]]|all].
    + right; intro F; apply N,F,H.
    + left; intros x H; destruct (IHp (extend x v)); [assumption|exfalso; apply (all x H);assumption].
  - change ({exists x,x<=v n /\ holds (extend x v) (embed p)}+
            {~exists x,x<=v n /\ holds (extend x v) (embed p)}).
    destruct (search _ (fun i => IHp (extend i v)) (v n)) as [[x H]|N].
    + left; now exists x.
    + right; intros [x [H P]]; exact (N x H P).
Defined.

Definition bounded_cases b : forall G x F, derives G (Le x (numeral b)) ->
  (forall H i, incl G H -> i<=b -> derives H (Eq x (numeral i)) -> derives H F) -> derives G F.
Proof.
  induction b as [|b IH]; intros G x F L K.
  - apply (K G 0); [apply incl_refl|lia|].
    exact (forward _ _ _ (arithmetic _ _ (order_zero x)) L).
  - eapply or_elim; [exact (forward _ _ _ (arithmetic _ _ (order_successor x (numeral b))) L)| |].
    + eapply IH; [apply here|]. intros H i inc range E; apply (K H i); [|lia|assumption].
      intros A HA; apply inc; now right.
    + apply (K _ (S b)); [intros A HA; now right|lia|apply here].
Defined.

Definition names G (s : nat -> term) v := forall i, derives G (Eq (s i) (numeral (v i))).
Definition evaluate G s v (N : names G s v) t :
  derives G (Eq (subst_term s t) (numeral (term_value v t))).
Proof.
  induction t; cbn [subst_term term_value]; try apply N; try apply eq_reflexivity.
  - apply successor, IHt.
  - eapply transitivity; [apply addition; eassumption|apply ArithmeticNumeralDeductions.add].
  - eapply transitivity; [apply multiplication; eassumption|apply ArithmeticNumeralDeductions.multiply].
  - eapply transitivity; [apply exponential, IHt|apply ArithmeticNumeralExponent.power].
Defined.

Definition reports G F P := ((P -> derives G F) * (~P -> derives G (Not F)))%type.
Definition reject_order G x y i j (X:derives G (Eq x (numeral i))) (Y:derives G (Eq y (numeral j)))
    (gt : j<i) (le : derives G (Le x y)) : derives G Bot.
Proof.
  apply (imp_elim _ _ _ (ArithmeticDiscreteOrder.successor_impossible G (numeral j))).
  eapply ArithmeticOrderDeductions.transitive; [exact (ArithmeticNumeralDeductions.order i (S j) gt G)|].
  eapply ArithmeticOrderDeductions.left_equality; [exact X|].
  eapply ArithmeticOrderDeductions.right_equality; eassumption.
Defined.
Definition compare_eq G s v (N : names G s v) t u :
  reports G (subst_formula s (Eq t u)) (term_value v t = term_value v u).
Proof.
  pose (X:=evaluate _ _ _ N t); pose (Y:=evaluate _ _ _ N u); split.
  - intro E; rewrite E in X; eapply transitivity; [exact X|now apply symmetry].
  - intro NE; apply imp_intro; destruct (lt_dec (term_value v u) (term_value v t)) as [L|L].
    + eapply reject_order; [apply under;exact X|apply under;exact Y|exact L|].
      eapply ArithmeticOrderDeductions.right_equality; [apply here|apply ArithmeticOrderDeductions.reflexive].
    + eapply reject_order; [apply under;exact Y|apply under;exact X|lia|].
      eapply ArithmeticOrderDeductions.left_equality; [apply here|apply ArithmeticOrderDeductions.reflexive].
Defined.
Definition compare_le G s v (N : names G s v) t u :
  reports G (subst_formula s (Le t u)) (term_value v t <= term_value v u).
Proof.
  pose (X:=evaluate _ _ _ N t); pose (Y:=evaluate _ _ _ N u); split.
  - intro L; eapply ArithmeticOrderDeductions.left_equality; [apply symmetry;exact X|].
    eapply ArithmeticOrderDeductions.right_equality; [apply symmetry;exact Y|now apply ArithmeticNumeralDeductions.order].
  - intro Nle; apply imp_intro; eapply reject_order; [apply under;exact X|apply under;exact Y|lia|apply here].
Defined.
Lemma shift_num i : shift_term (numeral i) = numeral i.
Proof. induction i;cbn;congruence. Qed.
Lemma rename_num i f : rename_term f (numeral i) = numeral i.
Proof. induction i;cbn;congruence. Qed.

Definition tail_names G s v (N : names G s v) H (inc:incl (map shift_formula G) H) i :
  derives H (Eq (shift_term (s i)) (numeral (v i))).
Proof.
  pose proof (renaming _ _ S (N i)) as R; cbn [rename_formula] in R.
  rewrite rename_num in R; exact (weaken _ _ _ inc R).
Defined.

Definition cons_num_names G s v (N:names G s v) x :
  names G (ArithmeticBoundedBlockSubstitution.cons (numeral x) s) (extend x v).
Proof. intros [|i]; [apply eq_reflexivity|apply N]. Defined.

Definition guard_num G s v (N:names G s v) b x (H:x<=v b) : derives G (Le (numeral x) (s b)).
Proof. eapply ArithmeticOrderDeductions.right_equality; [apply symmetry,N|now apply ArithmeticNumeralDeductions.order]. Defined.

Definition body_report p := forall G s v, names G s v ->
  reports G (subst_formula s (embed p)) (holds v (embed p)).

Definition under_bound G s v b p (N:names G s v) (R:body_report p) H
  (inc:incl (map shift_formula G) H)
  (L:derives H (Le (Var 0) (shift_term (s b)))) P
  (cases:forall J x, incl H J -> x<=v b ->
      reports J (subst_formula (lift_subst s) (embed p)) (holds (extend x v) (embed p)) ->
      derives J P) : derives H P.
Proof.
  apply (bounded_cases (v b) H (Var 0) P).
  - eapply ArithmeticOrderDeductions.right_equality; [exact (tail_names _ _ _ N _ inc b)|exact L].
  - intros J x inclJ Hx E; apply (cases J x inclJ Hx), R.
    intros [|i]; [exact E|eapply weaken; [exact inclJ|exact (tail_names _ _ _ N _ inc i)]].
Defined.

Definition all_report b p (R : body_report p) : body_report (PAll b p).
Proof.
  intros G s v N; split.
  - intro F; apply all_intro,imp_intro; rewrite ArithmeticDigitSubstitution.lift_shift.
    eapply (under_bound G s v b p N R); [intros A HA;now right|apply here|].
    intros J x inc Hx [P _]; apply P, F; exact Hx.
  - intro F; set (P := fun x => holds (extend x v) (embed p)).
    assert (D : forall x,{~P x}+{~~P x}) by (intro x; destruct (decide p (extend x v));unfold P;tauto).
    destruct (search _ D (v b)) as [[x [L X]]|all].
    2: { exfalso; apply F; intros x L; destruct (decide p (extend x v)); auto; exfalso; apply (all x L);assumption. }
    apply imp_intro. pose proof (all_elim _ _ (numeral x) (here G (subst_formula s (embed (PAll b p))))) as U.
    change (derives (subst_formula s (embed (PAll b p))::G)
      (Imp (Le (numeral x) (subst_term (replace_zero (numeral x))
            (subst_term (lift_subst s) (shift_term (Var b)))))
           (inst (numeral x) (subst_formula (lift_subst s) (embed p))))) in U.
    rewrite ArithmeticBoundedBlockSubstitution.body_inst, ArithmeticDigitSubstitution.lift_shift,instantiate_shift_term in U.
    eapply imp_elim; [apply under; exact (snd (R _ _ _ (cons_num_names _ _ _ N x)) X)|].
    eapply imp_elim; [exact U|apply under; exact (guard_num _ _ _ N _ _ L)].
Defined.

Definition ex_report b p (R:body_report p) : body_report (PEx b p).
Proof.
  intros G s v N; split.
  - intro F; destruct (search _ (fun i=>decide p (extend i v)) (v b)) as [[x [L X]]|absent].
    2: { exfalso; destruct F as [x [L X]]; exact (absent x L X). }
    apply (ex_intro _ _ (numeral x)).
    change (derives G (And (Le (numeral x) (subst_term (replace_zero (numeral x))
          (subst_term (lift_subst s) (shift_term (Var b)))))
        (inst (numeral x) (subst_formula (lift_subst s) (embed p))))).
    rewrite ArithmeticBoundedBlockSubstitution.body_inst,ArithmeticDigitSubstitution.lift_shift,instantiate_shift_term.
    apply and_intro; [exact (guard_num _ _ _ N _ _ L)|exact (fst (R _ _ _ (cons_num_names _ _ _ N x)) X)].
  - intro F; apply imp_intro; eapply ex_elim; [apply here|].

    eapply (under_bound G s v b p N R).
    + intros A HA; right; now right.
    + match goal with |- derives ?C _ => change (derives C (Le (Var 0) (shift_term (subst_term s (Var b))))) end; rewrite <-ArithmeticDigitSubstitution.lift_shift; eapply and_left,here.
    + intros J x inc Hx [_ negP]; eapply imp_elim; [apply negP;intro X;apply F;exists x;split;[exact Hx|exact X]|].
      eapply weaken; [exact inc|eapply and_right,here].
Defined.

Definition bounded_report p : body_report p.
Proof.
  induction p as [a| |p P q Q|p P q Q|p P q Q|b p R|b p R].
  - intros G s v N; destruct a; first [apply compare_eq|apply compare_le];exact N.
  - intros G s v N; split; [intros []|intro;apply imp_intro,here].
  - intros G s v N; destruct (P _ _ _ N) as [yesP noP], (Q _ _ _ N) as [yesQ noQ]; split.
    + intro H; apply imp_intro; destruct (decide p v) as [X|X].
      * apply under,yesQ,H,X.
      * eapply false_elim,imp_elim; [apply under,noP,X|apply here].
    + intro H; destruct (decide p v) as [X|X]; [|exfalso;apply H;cbn;tauto].
      apply imp_intro; eapply imp_elim; [apply under,noQ;intro Y;apply H;cbn;auto|].
      eapply imp_elim; [apply here|apply under,yesP,X].
  - intros G s v N; destruct (P _ _ _ N) as [yesP noP], (Q _ _ _ N) as [yesQ noQ]; split.
    + intros [X Y]; apply and_intro; auto.
    + intro H; apply imp_intro; destruct (decide p v) as [X|X].
      * eapply imp_elim; [apply under,noQ;intro Y;apply H;split;assumption|eapply and_right,here].
      * eapply imp_elim; [apply under,noP,X|eapply and_left,here].
  - intros G s v N; destruct (P _ _ _ N) as [yesP noP], (Q _ _ _ N) as [yesQ noQ]; split.
    + intro H; destruct (decide p v) as [X|X]; [apply or_left,yesP,X|apply or_right,yesQ;destruct H;tauto].
    + intro H; apply imp_intro; eapply or_elim; [apply here| |].
      * eapply imp_elim; [apply under,under,noP;intro X;apply H;now left|apply here].
      * eapply imp_elim; [apply under,under,noQ;intro X;apply H;now right|apply here].
  - now apply all_report.
  - now apply ex_report.
Defined.
Print Assumptions bounded_report.
