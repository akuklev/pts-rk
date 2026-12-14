(** The exponentially closed cut of streams lying below tower(i-k) for
    every external k. Equality and order are taken on the filter from
    Streams. The diagonal i itself lies in the cut. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import BinaryCodec Syntax Theories ArithmeticSemantics SuperexponentialCut
  EARelationalSemantics EARelationalModelLaws HSetSemantics.
From Pi1Models Require Import Streams.
From Pi1Models Require Filter.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Ltac gather :=
 repeat match goal with h : large ?P, g : large ?Q |- _ =>
   let both := fresh "both" in
   pose proof (Filter.join tests P Q (fun i => P i /\ Q i)
     (fun i a b => conj a b) h g) as both; clear h g;
   change (large (fun i => P i /\ Q i)) in both end;
 first [match goal with h : large ?P |- large ?Q =>
          refine (Filter.map tests P Q _ h); clear h; intros i evidence;
          repeat match goal with h : _ /\ _ |- _ => destruct h end end
       |apply Filter.all; intro i].

Definition small c := forall k, large (fun i => (value c i <= superexp_value (i-k))%N).
Definition carrier := {c : code_tree | small c}.
Definition val (x : carrier) := value (proj1_sig x).

Lemma twice x : (x+x <= 2^x)%N.
Proof.
 pose proof (@BinaryCodec.pow2_ge_twice (N.to_nat x)).
 destruct (N.eq_dec x 0); [subst; now compute|].
 specialize (H ltac:(lia)); change (2 * N.to_nat x <= 2 ^ N.to_nat x) in H.
 pose proof (N2Nat.inj_pow 2 x) as e; change (N.to_nat (2^x) = 2^N.to_nat x) in e; lia.
Qed.
Lemma tall n : (N.of_nat (2*n) <= superexp_value (n+4))%N.
Proof.
 induction n as [|n h]; [lia|].
 change (N.of_nat (2*S n) <= 2^superexp_value (n+4))%N.
 pose proof (twice (superexp_value (n+4))).
 assert (4 <= superexp_value (n+4))%N by
   (change (superexp_value 3 <= superexp_value (n+4))%N; apply superexp_value_increasing; lia).
 lia.
Qed.
Lemma diagonal_small : small (Atom 0).
Proof.
 intro k; pose proof (Filter.tail tests (2*k+8)) as h; fold large in h.
 gather; change (N.of_nat i <= superexp_value (i-k))%N.
 pose proof (tall (i-k-4)); replace (i-k-4+4) with (i-k) in H by lia; lia.
Qed.
Lemma constant_small k : small (const k).
Proof.
 intro j; refine (Filter.map tests _ _ _ (Filter.tail tests (k+j+4))).
 intros i hi; change (N.of_nat k <= superexp_value (i-j))%N.
 pose proof (tall (i-j-4)); replace (i-j-4+4) with (i-j) in H by lia; lia.
Qed.
Lemma below a b (hb : small b) (leq : large (fun i => (value a i <= value b i)%N)) : small a.
Proof. intro k; specialize (hb k); gather; lia. Qed.

Lemma operation a b c (ha : small a) (hb : small b)
 (bound : forall i u, (value a i <= u -> value b i <= u -> value c i <= 2^(2^u))%N) : small c.
Proof.
 intro k; specialize (ha (k+2)); specialize (hb (k+2)).
 pose proof (Filter.tail tests (k+2)) as ht; fold large in ht.
 gather; replace (i-k) with (S(S(i-(k+2)))) by lia.
 apply bound; assumption.
Qed.
Definition one_op f x := if Nat.eqb f 0 then un 0 x else un 1 x.
Definition two_op f x y := if Nat.eqb f 0 then bin 0 x y else bin 1 x y.
Lemma one_small f x (hx : small x) : small (one_op f x).
Proof.
 apply (operation x x); auto. intros i u a b; unfold one_op; destruct Nat.eqb.
 - change (N.succ (value x i) <= 2^(2^u))%N.
   pose proof (standard_exp_above u); pose proof (standard_exp_above (2^u)); lia.
 - change (2^value x i <= 2^(2^u))%N.
   apply N.pow_le_mono_r; [discriminate|pose proof (standard_exp_above u); lia].
Qed.
Lemma two_small f x y (hx : small x) (hy : small y) : small (two_op f x y).
Proof.
 apply (operation x y); auto. intros i u a b; unfold two_op; destruct Nat.eqb.
 - change (value x i+value y i <= 2^(2^u))%N.
   pose proof (twice u); pose proof (standard_exp_above (2^u)); lia.
 - change (value x i*value y i <= 2^(2^u))%N.
   eapply N.le_trans with (m := ((2^u)*(2^u))%N).
   + apply N.mul_le_mono; pose proof (standard_exp_above u); lia.
   + rewrite <- N.pow_add_r; apply N.pow_le_mono_r; [discriminate|apply twice].
Qed.

Definition number k : carrier := exist _ _ (constant_small k).
Definition diagonal : carrier := exist _ _ diagonal_small.
Definition unary f (x : carrier) : carrier := exist _ _ (one_small f _ (proj2_sig x)).
Definition binary f (x y : carrier) : carrier := exist _ _ (two_small f _ _ (proj2_sig x) (proj2_sig y)).

Definition model : ea_rel_structure :=
 {| er_carrier := carrier;
    er_equality := fun x y => large (fun i => val x i = val y i);
    er_zero := fun x => large (fun i => val x i = 0%N);
    er_successor := fun x y => large (fun i => N.succ (val x i) = val y i);
    er_exponent := fun x y => large (fun i => (2^val x i)%N = val y i);
    er_addition := fun x y z => large (fun i => (val x i + val y i)%N = val z i);
    er_multiplication := fun x y z => large (fun i => (val x i * val y i)%N = val z i);
    er_order := fun x y => large (fun i => (val x i <= val y i)%N);
    er_default := number 0 |}.

Ltac coordinates := cbn [model er_equality er_zero er_order er_addition er_multiplication
   er_successor er_exponent] in *; gather.
Lemma algebra : er_algebra model.
Proof.
 constructor.
 - intros; coordinates; reflexivity.
 - intros; coordinates; congruence.
 - intros; coordinates; congruence.
 - exists (number 0); coordinates; reflexivity.
 - intros; coordinates; congruence.
 - intros; split; intros; coordinates; congruence.
 - intros [|f] x; [exists (unary 0 x)|exists (unary 1 x)]; cbn [er_unary]; coordinates; reflexivity.
 - intros [|f]; cbn [er_unary]; intros; coordinates; congruence.
 - intros [|f]; cbn [er_unary]; intros; split; intros; coordinates; congruence.
 - intros [|f] x y; [exists (binary 0 x y)|exists (binary 1 x y)]; cbn [er_binary]; coordinates; reflexivity.
 - intros [|f]; cbn [er_binary]; intros; coordinates; congruence.
 - intros [|f]; cbn [er_binary]; intros; split; intros; coordinates; congruence.
 - intros; split; intros; coordinates; lia.
Qed.

