(** Standard arithmetic comparisons of the two actual deep encodings. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories ArithmeticSemantics BitAccess ComputationTraces
  TraceFormulas SuperexponentialCut EAInterpretation.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTableDigits
  ArithmeticTowerSyntax ArithmeticTowerMeaning ArithmeticTowerPacking ArithmeticHalvingDeductions
  ArithmeticHalvingOrder ArithmeticDoubleTowerDomain.
Module P := ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Module TS := ArithmeticTowerSyntax.ArithmeticTowerSyntax.
Module TM := ArithmeticTowerMeaning.ArithmeticTowerMeaning.
Module TP := ArithmeticTowerPacking.ArithmeticTowerPacking.
Module Dig := ArithmeticTableDigits.ArithmeticTableDigits.
Local Open Scope nat_scope.

Theorem width_agreement t b i :
  N.of_nat (Dig.digit t b i) = field_at b (N.of_nat t) i.
Proof.
  unfold Dig.digit, field_at. rewrite sequence_entry_arithmetic by apply field_base_nonzero.
  unfold field_base, pow2. rewrite Nat2N.inj_mod, Nat2N.inj_div, !Nat2N.inj_pow,
    Nat2N.inj_mul, N.pow_mul_r. reflexivity.
Qed.

Theorem shifted_endpoint h :
  N.of_nat (Bounds.tower h 2) = superexp_value (S (S h)).
Proof.
  induction h as [|h IH]; [reflexivity|].
  cbn [Bounds.tower]. rewrite Nat2N.inj_pow, superexp_value_step. now rewrite <- IH.
Qed.

Definition hw_env (v : nat -> nat) i := N.of_nat (v i).

Theorem exact_graphs v :
  P.holds v (TS.tower (P.Var 0) (P.Var 1)) <->
  formula_denote (hw_env v)
    (bounded_tower_formula (succ (succ (Var 0))) (Var 1)).
Proof.
  rewrite TP.tower_exact, bounded_tower_formula_value.
  change (v 1%nat = Bounds.tower (v 0%nat) 2 <->
    N.of_nat (v 1%nat) = superexp_value (N.to_nat (N.succ (N.succ (N.of_nat (v 0%nat)))))).
  rewrite !N2Nat.inj_succ, Nat2N.id, <- shifted_endpoint.
  split; [apply f_equal|apply Nat2N.inj].
Qed.

(** A row i of a project segment at height h occurs at Hw field h-i of
    the Hw trace of height h+2. The final two Hw fields contain 1 and 0. *)
Theorem reversed_rows T b M h z c i :
  (forall j, j <= h -> TM.step T b M j) ->
  bounded_trace (fun x y => y = (2 ^ x)%N) z (N.to_nat z) (S (S h)) 0%N c ->
  i <= h -> N.of_nat (Dig.digit T b i) = field_at (N.to_nat z) c (h-i).
Proof.
  intros rows trace bound.
  rewrite (proj1 (TM.steps_exact T b M h rows i bound)), shifted_endpoint.
  rewrite (@bounded_trace_function_field (fun x => (2 ^ x)%N) _ _ _ _ _ _ trace) by lia.
  replace (S (S h) - (h - i)) with (S (S i)) by lia. reflexivity.
Qed.

Theorem half_graphs v :
  P.holds v (ArithmeticHalvingDeductions.half (P.Var 0) (P.Var 1)) <->
  formula_denote (hw_env v) (half_graph_formula (Var 0) (Var 1)).
Proof.
  rewrite half_graph_formula_denote. unfold n_half_graph.
  change (v 0%nat = v 1%nat + v 1%nat \/ v 0%nat = S (v 1%nat + v 1%nat) <->
    N.of_nat (v 0%nat) = (N.of_nat (v 1%nat) + N.of_nat (v 1%nat))%N \/
    N.of_nat (v 0%nat) = N.succ (N.of_nat (v 1%nat) + N.of_nat (v 1%nat))).
  lia.
Qed.

Example same_height_graph_counterexample :
  P.holds (fun i => match i with 0 => 0 | _ => 2 end)
    (TS.tower (P.Var 0) (P.Var 1)) /\
  ~formula_denote (fun _ => 0%N) (bounded_tower_formula zero (succ (succ zero))).
Proof. split; [apply TP.tower_exact; reflexivity|rewrite bounded_tower_formula_value; discriminate]. Qed.

(** Even after aligning heights, the canonical code cannot be passed through.
    At project h=1 use width 4, low fields [2;4]. Hw h=3 uses width 4,
    low fields [4;2;1;0]. Both use the same terminal value and width. *)
Example same_width_counterexample :
  P.holds (fun i => match i with 0 => 1 | 1 | 2 => 4 | _ => 66 end)
    (TS.segment (P.Var 0) (P.Var 1) (P.Var 2) (P.Var 3)) /\
  bounded_trace (fun x y => y = (2 ^ x)%N) 4%N 4 3 0%N 292%N /\
  ~bounded_trace (fun x y => y = (2 ^ x)%N) 4%N 4 3 0%N 66%N.
Proof.
  split.
  - apply TM.segment_exact. cbn [P.term_value]. split; [lia|]. split; [lia|]. split; [apply Nat.le_trans with (m:=2^7); [vm_compute; repeat constructor|apply Nat.pow_le_mono_r; lia]|].
    intros [|[|i]] Hi; try lia.
    + exists 2. split; [lia|]. split; [reflexivity|left; auto].
    + exists 4. split; [lia|]. split; [reflexivity|right]. exists 0. split; [lia|]. split; [reflexivity|].
      exists 2; repeat split; try lia; reflexivity.
  - split.
    + unfold bounded_trace. split; [reflexivity|]. split; [reflexivity|]. split.
      * intros [|[|[|[|i]]]] Hi; try lia; vm_compute; discriminate.
      * intros [|[|[|i]]] Hi; try lia; reflexivity.
    + intro H. specialize (proj2 (proj2 (proj2 H)) 0 ltac:(lia)) as E.
      discriminate E.
Qed.
Print Assumptions exact_graphs.
Print Assumptions reversed_rows.
Print Assumptions width_agreement.
Print Assumptions half_graphs.
Print Assumptions same_height_graph_counterexample.
Print Assumptions same_width_counterexample.
