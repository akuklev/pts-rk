From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import BinaryCodec Syntax Theories ArithmeticSemantics
  EARelationalSemantics EARelationalModelLaws HSetSemantics.
From Pi1Models Require Import Arithmetic Streams Bounded.
From Pi1Models Require Filter.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Lemma decide_eq (classic : h_classical) (a b : carrier) :
 large (fun i => val a i = val b i) \/ large (fun i => val a i <> val b i).
Proof.
 exact (split_test classic (fun j => match j with 0 => a | _ => b end)
   (Eq (Var 0) (Var 1)) (B_Eq _ _)).
Qed.
Lemma decide_le (classic : h_classical) (a b : carrier) :
 large (fun i => (val a i <= val b i)%N) \/ large (fun i => ~ (val a i <= val b i)%N).
Proof.
 exact (split_test classic (fun j => match j with 0 => a | _ => b end)
   (le (Var 0) (Var 1)) (B_Rel2 _ _ _)).
Qed.
Lemma laws (classic : h_classical) : er_base_laws model.
Proof.
 constructor; intros; cbn [model er_zero er_successor er_equality er_order
   er_addition er_multiplication er_exponent] in *.
 - intro eqn; apply (Filter.proper tests classic); fold large; gather; lia.
 - gather; lia.
 - gather; lia.
 - gather; lia.
 - gather; nia.
 - gather; nia.
 - gather; match goal with h : _ = 0%N |- _ => rewrite h in * end; cbn in *; lia.
 - gather; match goal with h : N.succ _ = _ |- _ => rewrite <-h in * end;
   rewrite N.pow_succ_r' in *; lia.
 - split; intros; gather; lia.
 - split.
   + intros; match goal with |- _ \/ large (fun i => val ?x i = val ?y i) => destruct (decide_eq classic x y) end;
     [right; assumption|left; gather; lia].
   + intros [h|h]; gather; lia.
Qed.

Definition predecessor (x : carrier) : carrier.
Proof.
 refine (exist _ (un 3 (proj1_sig x)) (below _ _ (proj2_sig x) _)).
 apply Filter.all; intro i; change (N.pred (val x i) <= val x i)%N; lia.
Defined.

Lemma induction (classic : h_classical) p (wf : formula_wf TEA p = true)
 (bp : bounded p) : er_formula_induction model p.
Proof.
 intros rho zero step x; pose (at_value := fun y => transfer classic p bp (er_extend model y rho) wf).
 apply (proj2 (at_value x)).
 destruct (split_test classic (er_extend model x rho) p bp) as [yes|no]; [exact yes|].
 pose (j := first rho p x).
 assert (base : er_zero model (number 0)) by (apply Filter.all; reflexivity).
 pose proof (proj1 (at_value (number 0)) (zero (number 0) base)) as z.
 assert (minimum : large (fun i =>
   ~formula_denote (extend_valuation (val j i) (env rho i)) p /\
   forall y, (y < val j i)%N -> formula_denote (extend_valuation y (env rho i)) p)).
 { eapply Filter.map; [|exact no]; intros i bad; apply first_fails; [exact bp|].
   exists (val x i); split; [reflexivity|]; intro ok; apply bad,(proj2 (extend_at rho x i p)),ok. }
 pose (u := predecessor j).
 assert (lower : large (holds (er_extend model u rho) p)).
 { refine (Filter.join tests _ _ _ _ minimum z); intros i [bad least] good.
   apply (proj1 (extend_at rho (number 0) i p)) in good.
   apply (proj2 (extend_at rho u i p)); apply least.
   change (N.pred (val j i) < val j i)%N; destruct (val j i); [contradiction|lia]. }
 assert (suc : er_successor model u j).
 { refine (Filter.join tests _ _ _ _ minimum z); intros i [bad least] good.
   apply (proj1 (extend_at rho (number 0) i p)) in good.
   change (N.succ (N.pred (val j i)) = val j i); destruct (val j i); [contradiction|lia]. }
 pose proof (proj1 (at_value j) (step u j suc (proj2 (at_value u) lower))) as yes.
 exfalso; apply (Filter.proper tests classic); refine (Filter.join tests _ _ _ _ minimum yes).
 intros i [reject _] good; apply reject, (proj1 (extend_at rho j i p)),good.
Qed.

Theorem ea (classic : h_classical) : er_model model.
Proof.
 apply (er_model_from_value_laws model classic algebra (laws classic)).
 intros p bp; apply delta0b_correct in bp as [wf bp]; exact (induction classic p wf bp).
Qed.
Print Assumptions ea.

