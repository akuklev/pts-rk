(** The additive and multiplicative stabilizers in an arbitrary relational
    EA model. Formulas retain the original parameters below both binders. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
 EARelationalValueHelpers EANativeModelLaws EANativeOrder EASumAdditionLaws EASumMultiplicationLaws
 EANativeCodingAlgebra EANativeTermAlgebra HSetSemantics.
From Pi1Reflection Require Guard.
Unset Implicit Arguments.

Definition stabilizes M f (D : er_carrier M -> Prop) x :=
 forall s, D s -> forall r, er_binary M f s x r -> D r.
Definition additive M := stabilizes M 0.
Definition polynomial M D := stabilizes M 1 (additive M D).
Definition initial M (D : er_carrier M -> Prop) :=
 forall x y, er_order M x y -> D y -> D x.
Definition definable M (D : er_carrier M -> Prop) :=
 exists p rho, formula_wf TEA p = true /\
   forall x, er_formula_denote M (er_extend M x rho) p <-> D x.

Definition args t j := match j with 0 => t | S k => Var (S(S k)) end.
Definition code f p := All (Imp (subst (args (Var 0)) p)
                                 (subst (args (Fn2 f (Var 0) (Var 1))) p)).
Lemma represent M (A : er_algebra M) f D (legal : fn2_ok TEA f = true) :
 definable M D -> definable M (stabilizes M f D).
Proof.
 intros [p [rho [wf represents]]]; exists (code f p),rho; split.
 - cbn [code formula_wf]; apply andb_true_iff; split; apply formula_wf_subst;
   try assumption; intros [|k]; cbn [args term_wf]; try reflexivity; now rewrite legal.
 - intro x.
   assert (arg : forall s t v, er_term_denote M (er_extend M s (er_extend M x rho)) t v ->
     (er_formula_denote M (er_extend M s (er_extend M x rho)) (subst (args t) p) <-> D v)).
   { intros s t v h; rewrite <- (represents v); apply (er_formula_denote_subst M A);
     intros [|k]; [exact h|apply (er_eq_refl M A)]. }
   split; intros h s ds.
   + intros r op; pose (env := er_extend M s (er_extend M x rho)).
     apply (proj1 (arg s _ r (er_fn2_eval M env f (Var 0) (Var 1) s x r
       (er_var_eval M A env 0) (er_var_eval M A env 1) op))).
     apply h,(proj2 (arg s _ s (er_var_eval M A env 0))),ds.
   + pose (env := er_extend M s (er_extend M x rho)).
     destruct (er_binary_total M A f s x) as [r op].
     apply (proj2 (arg s _ r (er_fn2_eval M env f (Var 0) (Var 1) s x r
       (er_var_eval M A env 0) (er_var_eval M A env 1) op))).
     exact (h s (proj1 (arg s _ s (er_var_eval M A env 0)) ds) r op).
Qed.

Section Laws.
Context (M : ea_rel_structure) (classic : h_classical) (HM : er_model M).
Let A := er_model_algebra M HM.
Let base := ean_model_base_laws M classic HM.
Variable D : er_carrier M -> Prop.
Hypothesis down : initial M D.
Hypothesis zeroD : forall z, er_zero M z -> D z.
Hypothesis succD : forall x y, er_successor M x y -> D x -> D y.

Lemma equality_down x y : er_equality M x y -> er_order M x y.
Proof.
 intro eqn; apply (proj1 (er_order_proper M A x x x y (er_eq_refl M A x) eqn)).
 exact (ean_order_reflexive M classic HM x).
Qed.
Lemma add_down : initial M (additive M D).
Proof.
 intros x y leq ay s ds r sx; destruct (er_binary_total M A 0 s y) as [t sy].
 exact (down r t (proj1 (eas_add_order M classic HM s x r y t sx sy) leq) (ay s ds t sy)).
Qed.
Lemma add_zero z (hz : er_zero M z) : additive M D z.
Proof. intros s ds r add; apply (down r s); [apply equality_down,(erb_add_zero M base s z r hz add)|exact ds]. Qed.
Lemma add_succ x y (xy : er_successor M x y) (ax : additive M D x) : additive M D y.
Proof.
 intros s ds r sy; destruct (proj1 (eas_add_successor M A base s x y r xy) sy) as [u [su ur]].
 exact (succD u r ur (ax s ds u su)).
Qed.
Lemma add_sum x y t (xy : er_addition M x y t) (ax : additive M D x) (ay : additive M D y) :
 additive M D t.
Proof.
 intros s ds r sr; destruct (proj2 (eas_add_associative M classic HM s x y r)
   (ex_intro _ t (conj xy sr))) as [v [sv vr]]; exact (ay v (ax s ds v sv) r vr).
Qed.
Lemma add_in x : additive M D x -> D x.
Proof.
 intros ax; destruct (er_zero_total M A) as [z hz].
 apply (ax z (zeroD z hz)); apply (proj2 (eas_add_commutative M classic HM z x x)).
 apply (proj2 (er_add_zero_iff M A base x z x hz)),er_eq_refl,A.
Qed.
Lemma mul_group a b c r t (bc : er_multiplication M b c t) (ar : er_multiplication M a t r) :
 exists v, er_multiplication M a b v /\ er_multiplication M v c r.
Proof.
 pose (rho := erv_values M a b c c).
 pose proof (ent_mul_associative M classic HM rho (Var 0) (Var 1) (Var 2)) as eqn.
 pose proof (er_equal_term_evaluations M A rho _ _ eqn r) as agree.
 unfold mul in agree.
 rewrite (erv_binary_right M A rho 1 _ (Var 2) c r (er_var_eval M A rho 2)),
         (erv_binary_left M A rho 1 (Var 0) _ a r (er_var_eval M A rho 0)) in agree.
 setoid_rewrite (erv_binary_variables M A) in agree.
 exact (proj2 agree (ex_intro _ t (conj bc ar))).
Qed.
Lemma poly_in x : polynomial M D x -> additive M D x.
Proof.
 intro ix; destruct (er_zero_total M A) as [z hz]; destruct (er_unary_total M A 0 z) as [o ho].
 apply (ix o (add_succ _ _ ho (add_zero _ hz))).
 apply (proj2 (eas_mul_commutative M classic HM o x x)).
 apply (proj2 (eas_mul_successor M A base x z o x ho)); exists z; split.
 - apply (proj2 (er_mul_zero_iff M A base x z z hz)),hz.
 - apply (proj2 (eas_add_commutative M classic HM z x x)).
   apply (proj2 (er_add_zero_iff M A base x z x hz)),er_eq_refl,A.
Qed.
Theorem poly_down : initial M (polynomial M D).
Proof.
 intros x y xy iy s sa r sr; destruct (er_binary_total M A 1 s y) as [t st].
 apply (add_down r t); [|exact (iy s sa t st)].
 eapply (eas_mul_monotone M classic HM x y s); [exact xy| |];
   apply (proj1 (eas_mul_commutative M classic HM s _ _)); assumption.
Qed.
Theorem four :
 (forall z, er_zero M z -> polynomial M D z) /\
 (forall x y, er_successor M x y -> polynomial M D x -> polynomial M D y) /\
 (forall x y t, er_addition M x y t -> polynomial M D x -> polynomial M D y -> polynomial M D t) /\
 (forall x y t, er_multiplication M x y t -> polynomial M D x -> polynomial M D y -> polynomial M D t).
Proof.
 split; [intros z hz s sa r sr; exact (add_zero r (proj1 (er_mul_zero_iff M A base s z r hz) sr))|].
 split.
 - intros x y xy ix s sa r sr; destruct (proj1 (eas_mul_successor M A base s x y r xy) sr) as [u [ux sum]].
   exact (add_sum u s r sum (ix s sa u ux) sa).
 - split; intros x y t xy ix iy s sa r sr.
   + destruct (proj1 (eas_mul_distributive M classic HM s x y t r xy) sr) as [u [v [sx [sy uv]]]].
     exact (add_sum u v r uv (ix s sa u sx) (iy s sa v sy)).
   + destruct (mul_group s x y r t xy sr) as [u [sx uy]]; exact (iy u (ix s sa u sx) r uy).
Qed.
Theorem guard_inside (def : definable M D) x :
 Guard.guarded M (definable M) x -> polynomial M D x.
Proof.
 intros good; destruct four as [z [s [a m]]].
 exact (good _ (represent M A 1 _ eq_refl (represent M A 0 _ eq_refl def)) z s a m).
Qed.

Theorem nonadditive_witness (def : definable M D) x y t
 (first : D x) (second : D y) (sum : er_addition M x y t) (outside : ~D t) :
 D y /\ ~Guard.guarded M (definable M) y.
Proof.
 split; [exact second|intro good].
 exact (outside (poly_in y (guard_inside def y good) x first t sum)).
Qed.
End Laws.
Print Assumptions guard_inside.
Print Assumptions poly_down.
Print Assumptions nonadditive_witness.

From Stdlib Require Import NArith.NArith Lia.
From Pi1Models Require Import Arithmetic Streams Model TowerCut Product.
From Pi1Models Require Filter.
Local Open Scope nat_scope.

(** For the actual Hw tower cut even the additive stabilizer detects
    standardness. If x is nonstandard, the truncated difference d-x is
    in S, but adding x reaches or exceeds the diagonal d. *)
Theorem additive_standard (classic : h_classical) x :
 additive model inside x <-> Guard.standard model x.
Proof.
 split.
 - intro ax; apply classic; intro nonstandard.
   pose (s := gap x).
   assert (ins : inside s) by (apply (characterize classic),gap_fits; assumption).
   pose (t := binary 0 s x).
   assert (sum : er_addition model s x t) by (apply Filter.all; reflexivity).
   pose proof (proj1 (characterize classic t) (ax s ins t sum) 1) as cap.
   apply (Filter.proper tests classic).
   refine (Filter.join tests _ _ _ _ cap (Filter.tail tests 1)); intros i b tail.
   change (N.to_nat (val (gap x) i + val x i) <= i-1) in b.
   rewrite N2Nat.inj_add,gap_value in b; lia.
 - intros [k represented] s ins r sum; apply (characterize classic); intro j.
   pose proof (standard_value _ _ represented) as standard.
   pose proof (proj1 (characterize classic s) ins (j+k)) as cap.
   pose proof (Filter.tail tests (j+k)) as tail; fold large in tail.
   refine (Filter.join tests _ _ _ _ sum _); [|exact (Filter.join tests _ _ _
     (fun i a b => conj a b) standard (Filter.join tests _ _ _ (fun i a b => conj a b) cap tail))].
   intros i total [eqn [bound far]]; rewrite <-total,N2Nat.inj_add,eqn,Nat2N.id; lia.
Qed.
Theorem polynomial_standard (classic : h_classical) x :
 polynomial model inside x <-> Guard.standard model x.
Proof.
 split.
 - intro ix; apply (proj1 (additive_standard classic x)).
   assert (one : additive model inside (number 1)).
   { apply (additive_standard classic); exists 1; apply numeral. }
   apply (ix _ one x), Filter.all; intro i; change (1 * val x i = val x i)%N; lia.
 - intros std s sa r row; apply (additive_standard classic).
   exact (Guard.binary_standard model (ea classic) 1 s x r (or_intror eq_refl) row
           (proj1 (additive_standard classic s) sa) std).
Qed.
Print Assumptions additive_standard.
Print Assumptions polynomial_standard.

