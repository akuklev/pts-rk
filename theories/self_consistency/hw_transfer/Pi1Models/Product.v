(** The free parameter is the diagonal d. In the matrix the variables are
    y,x,d; the bounded universal introduces h. The projected motive says
    that no tower value y witnesses a height h <= d with d <= h+x. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import BinaryCodec Syntax Theories ArithmeticSemantics SuperexponentialCut
 EASumSemantics EARelationalSemantics EARelationalModelLaws HSetSemantics
 EAAckermannNumerals EANativeFiniteSemantics EANativeInduction.
From Pi1Models Require Import Arithmetic Streams Bounded Model TowerCut.
From Pi1Models Require Filter.
From Pi1Reflection Require Guard Obstruction.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition matrix :=
 All (Imp (le (Var 0) (Var 3))
       (Imp (le (Var 3) (add (Var 0) (Var 2)))
            (Not (bounded_tower_formula (Var 0) (Var 1))))).
Definition motive := All matrix.
Lemma matrix_syntax : delta0b TEA matrix = true /\ scoped 3 matrix = true.
Proof. split; reflexivity. Qed.

Definition family M (P : er_carrier M -> Prop) :=
 exists B rho, delta0b TEA B = true /\
   forall x, er_formula_denote M (er_extend M x rho) (All B) <-> P x.
Definition selected x := er_formula_denote model (er_extend model x (fun _ => diagonal)) motive.

Lemma reading (classic : h_classical) x : selected x <->
 forall y : carrier, large (fun i => forall h,
   h <= i -> i <= h + N.to_nat (val x i) -> val y i <> superexp_value h).
Proof.
 pose proof (proj1 matrix_syntax) as ok; apply delta0b_correct in ok as [wf bp].
 unfold selected,motive; cbn [er_formula_denote]; split; intros all y.
 - pose proof (proj1 (transfer classic matrix bp _ wf) (all y)) as h.
   eapply Filter.map; [|exact h]; intros i row j hi crosses.
   specialize (row (N.of_nat j)); unfold le,add in row; cbn [formula_denote term_denote arithmetic_fn2] in row.
   specialize (row ltac:(change (N.of_nat j <= N.of_nat i)%N; lia)
                   ltac:(change (N.of_nat i <= N.of_nat j + val x i)%N; lia)).
   rewrite bounded_tower_formula_value in row; exact (ltac:(
     change (val y i <> superexp_value (N.to_nat (N.of_nat j))) in row; now rewrite Nat2N.id in row)).
 - apply (proj2 (transfer classic matrix bp _ wf)); eapply Filter.map; [|exact (all y)].
   intros i row h; unfold le,add; cbn [formula_denote term_denote arithmetic_fn2].
   intros first crosses hit; apply bounded_tower_formula_value in hit.
   apply (row (N.to_nat h)); [change (h <= N.of_nat i)%N in first; lia
                            |change (N.of_nat i <= h + val x i)%N in crosses; lia|exact hit].
Qed.

Lemma numeral k : eaa_index_value model k (number k).
Proof.
 induction k; [apply Filter.all; reflexivity|]; exists (number k); split; [exact IHk|].
 apply Filter.all; intro i; change (N.succ (N.of_nat k) = N.of_nat (S k)); now rewrite Nat2N.inj_succ.
Qed.
Lemma standard_value k x : eaa_index_value model k x ->
 large (fun i => val x i = N.of_nat k).
Proof.
 revert x; induction k; intros x h; [exact h|]; destruct h as [u [prev step]]; specialize (IHk u prev).
 cbn [model er_successor] in step; gather; lia.
Qed.
Lemma unbounded_value (classic : h_classical) x (out : ~Guard.standard model x) k :
 large (fun i => k < N.to_nat (val x i)).
Proof.
 destruct (decide_le classic x (number k)) as [bounded|big].
 - exfalso; apply out; destruct (enfs_below_index model classic (ea classic) k (number k) x
                                 (numeral k) bounded) as [j [_ h]]; now exists j.
 - eapply Filter.map; [|exact big]; intros i h; change (~ (val x i <= N.of_nat k)%N) in h; lia.
Qed.

Definition gap (x : carrier) : carrier.
Proof.
 refine (exist _ (bin 2 (Atom 0) (proj1_sig x)) (below _ _ diagonal_small _)).
 apply Filter.all; intro i; change (N.of_nat i - val x i <= N.of_nat i)%N; lia.
Defined.
Lemma gap_value x i : N.to_nat (val (gap x) i) = i - N.to_nat (val x i).
Proof. change (N.to_nat (N.of_nat i - val x i) = i - N.to_nat (val x i)); now rewrite N2Nat.inj_sub,Nat2N.id. Qed.
Lemma gap_fits (classic : h_classical) x (out : ~Guard.standard model x) : margins (gap x).
Proof.
 intro k; eapply Filter.map; [|exact (unbounded_value classic x out k)].
 intros i big; rewrite gap_value; apply Nat.sub_le_mono_l; now apply Nat.lt_le_incl.
Qed.

Theorem defines_standard (classic : h_classical) x : selected x <-> Guard.standard model x.
Proof.
 rewrite reading by exact classic; split.
 - intros all; apply classic; intro out.
   pose (t := raised (gap x) (gap_fits classic x out)); specialize (all t).
   apply (Filter.proper tests classic); fold large; gather.
   specialize (evidence (i-N.to_nat (val x i)) ltac:(lia) ltac:(lia)).
   apply evidence; change (superexp_value (N.to_nat (val (gap x) i)) = superexp_value (i-N.to_nat (val x i))); now rewrite gap_value.
 - intros [k represented] y; pose proof (standard_value k x represented) as standard.
   pose proof (proj2_sig y (S k)) as bound; change (large (fun i => (val y i <= superexp_value (i-S k))%N)) in bound.
   pose proof (Filter.tail tests (S k)) as tail; fold large in tail.
   gather; intros h hi crosses hits; subst; assert (N.to_nat (val x i) = k) by lia.
   match goal with eqn : val y i = superexp_value h |- _ => rewrite eqn in * end.
   match goal with cap : (superexp_value h <= _)%N |- _ => apply tower_order in cap end; lia.
Qed.

Theorem product_guard (classic : h_classical) x :
 Guard.guarded model (family model) x <-> Guard.standard model x.
Proof.
 assert (named : family model (Guard.standard model)).
 { exists matrix,(fun _ => diagonal); split; [exact (proj1 matrix_syntax)|exact (defines_standard classic)]. }
 split.
 - intro good; apply (good _ named).
   + intros z zero; now exists 0.
   + intros a b suc [k hk]; exists (S k); now exists a.
   + intros a b c row; exact (Guard.binary_standard model (ea classic) 0 a b c (or_introl eq_refl) row).
   + intros a b c row; exact (Guard.binary_standard model (ea classic) 1 a b c (or_intror eq_refl) row).
 - intros standard P _; apply (proj2 (Guard.powerset model (ea classic) x) standard P I).
Qed.

Lemma half_nonstandard (classic : h_classical) : ~Guard.standard model half.
Proof.
 intros [k rep]; pose proof (standard_value k half rep) as std.
 pose proof (Filter.tail tests (2*k+4)) as tail; fold large in tail.
 apply (Filter.proper tests classic); fold large; gather; pose proof (half_value i); pose proof (halves i); lia.
Qed.
Theorem counterexample (classic : h_classical) :
 inside half /\ Guard.guarded model (ean_bounded_definable model) half /\
 ~Guard.guarded model (family model) half.
Proof.
 split; [apply (characterize classic),half_fits|]; split; [apply Guard.bounded_motives; auto using ea|].
 rewrite product_guard by exact classic; apply half_nonstandard,classic.
Qed.
Print Assumptions matrix_syntax.
Print Assumptions defines_standard.
Print Assumptions product_guard.
Print Assumptions counterexample.

