(** The original Hw S and 2S on the constructed EA model. Membership in S
    means that the height remains below the diagonal by every finite margin. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import BinaryCodec Syntax Theories ArithmeticSemantics SuperexponentialCut
 EAInterpretation EARelationalSemantics EARelationalModelLaws HSetSemantics EASumSemantics
 EANativeTowerSemantics EANativeCutSum.
From Pi1Models Require Import Arithmetic Streams Bounded Model.
From Pi1Models Require Filter.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition inside := eas_domain model superexp_cut_template.
Definition doubled := eas_domain model double_superexp_cut_template.
Definition margins (a : carrier) := forall k,
 large (fun i => N.to_nat (val a i) <= i-k).

Lemma tower_order j k : (superexp_value j <= superexp_value k)%N <-> j <= k.
Proof.
 split; [|apply superexp_value_increasing].
 intro h; destruct (Nat.le_gt_cases j k); auto.
 pose proof (@superexp_value_increasing (S k) j ltac:(lia)).
 rewrite superexp_value_step in H0; pose proof (standard_exp_above (superexp_value k)); lia.
Qed.
Lemma coded (classic : h_classical) (a t : carrier) :
 ent_bounded_tower model a t <-> large (fun i => val t i = superexp_value (N.to_nat (val a i))).
Proof.
 pose (rho := fun j : nat => match j with 0 => a | _ => t end).
 pose (p := bounded_tower_formula (Var 0) (Var 1)).
 rewrite <- (ent_bounded_tower_denote model classic (ea classic) rho (Var 0) (Var 1) a t
                (er_var_eval model algebra rho 0) (er_var_eval model algebra rho 1)).
 fold p. rewrite (transfer classic p (bounded_tower_formula_bounded _ _) rho
   (bounded_tower_formula_language (Var 0) (Var 1) eq_refl eq_refl)).
 split; apply Filter.map; intro i; unfold holds,p; rewrite bounded_tower_formula_value; auto.
Qed.
Lemma domain (classic : h_classical) a : inside a <-> exists t, ent_bounded_tower model a t.
Proof.
 exact (ent_superexp_denote model classic (ea classic) (fun _ => a) (Var 0) a
    (er_var_eval model algebra (fun _ => a) 0)).
Qed.
Definition raised (a : carrier) (fit : margins a) : carrier.
Proof.
 refine (exist _ (un 2 (proj1_sig a)) _); intro k.
 exact (Filter.map tests _ _ (fun i h => @superexp_value_increasing _ _ h) (fit k)).
Defined.
Theorem characterize (classic : h_classical) a : inside a <-> margins a.
Proof.
 rewrite domain by exact classic; split.
 - intros [t row] k; apply (coded classic) in row; pose proof (proj2_sig t k) as small.
   refine (Filter.join tests _ _ _ _ row small); intros i eqn cap; apply tower_order; now rewrite <-eqn.
 - intro fit; exists (raised a fit); apply (coded classic),Filter.all; reflexivity.
Qed.

Lemma halves i : 2*Nat.div2 i <= i < 2*Nat.div2 i+2.
Proof.
 revert i; fix ih 1; intros [|[|i]]; cbn [Nat.div2]; try lia; specialize (ih i); lia.
Qed.
Definition half : carrier.
Proof.
 refine (exist _ (un 4 (Atom 0)) (below _ _ diagonal_small _)); apply Filter.all; intro i.
 change (N.div2 (N.of_nat i) <= N.of_nat i)%N; rewrite <- Nat2N.inj_div2; pose proof (halves i); lia.
Defined.
Lemma half_value i : N.to_nat (val half i) = Nat.div2 i.
Proof. change (N.to_nat (N.div2 (N.of_nat i)) = Nat.div2 i); now rewrite N2Nat.inj_div2,Nat2N.id. Qed.
Lemma half_fits : margins half.
Proof.
 intro k; refine (Filter.map tests _ _ _ (Filter.tail tests (2*k))).
 intros i hi; rewrite half_value; pose proof (halves i); lia.
Qed.
Definition half_tower := raised half half_fits.

Lemma growth i : 28 <= i -> (N.of_nat (2*i+1) < val half_tower i)%N.
Proof.
 intro hi; change (N.of_nat (2*i+1) < superexp_value (N.to_nat (val half i)))%N.
 rewrite half_value; pose proof (halves i).
 set (n := Nat.div2 i) in *.
 pose proof (tall (n-6)) as low; replace (n-6+4) with (n-2) in low by lia.
 replace (superexp_value n) with (superexp_value (S(S(n-2)))) by (f_equal; lia).
 rewrite !superexp_value_step; pose proof (twice (superexp_value (n-2)));
 pose proof (twice (2^superexp_value (n-2))); lia.
Qed.

Lemma double_bound (classic : h_classical) t : doubled t ->
 large (fun i => (val t i <= N.of_nat (2*i+1))%N).
Proof.
 intro dt; apply (proj1 (eanc_double_cut_denote model classic algebra t)) in dt as [q [split_q cq]].
 pose proof (proj1 (characterize classic q) cq 0) as cap.
 destruct split_q as [even|[s [twice_q odd]]].
 - cbn [model er_addition] in even; gather; lia.
 - cbn [model er_addition er_successor] in twice_q,odd; gather; lia.
Qed.
Theorem escape (classic : h_classical) :
 inside half /\ ent_bounded_tower model half half_tower /\ ~doubled half_tower.
Proof.
 split; [apply (characterize classic),half_fits|]; split.
 - apply (coded classic),Filter.all; reflexivity.
 - intro hit; pose proof (double_bound classic _ hit) as cap.
   apply (Filter.proper tests classic); fold large.
   pose proof (Filter.tail tests 28) as tail; fold large in tail; gather.
   pose proof (growth i); lia.
Qed.
Print Assumptions characterize.
Print Assumptions escape.

