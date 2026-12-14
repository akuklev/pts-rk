(** Count native TPred syntax nodes without constructing the expanded matrix.
    Each copy in a graph, including both copies of a shared term, is counted. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas SyntaxCodec BinaryCodec.
From PTSrk.SelfConsistency Require Import ArithmeticTermGraphs ArithmeticTraceSyntax
  ArithmeticProgramTrace ArithmeticCheckerRules ArithmeticCheckerProgram
  ArithmeticClauseFormula ArithmeticHornProofs ArithmeticTableDigits.
From PTSHw Require HWFormulaCodec HWFormulaC.
Module EA := HWFormulaCodec.EA.
Module TS := ArithmeticTraceSyntax.ArithmeticTraceSyntax.
Module TG := ArithmeticTermGraphs.ArithmeticTermGraphs.
Open Scope N_scope.

Fixpoint graph_nodes (t : EA.term) : N :=
  match t with
  | EA.Var _ => 3 | EA.Zero => 2
  | EA.Succ t | EA.Exp t => 13 + graph_nodes t
  | EA.Add s t | EA.Mul s t => 24 + graph_nodes s + graph_nodes t
  end.

Fixpoint trace_nodes (a : TS.trace_formula) : N :=
  match a with
  | TS.TEq s t | TS.TLe s t => 23 + graph_nodes s + graph_nodes t
  | TS.TFalse => 4
  | TS.TAnd a b => 3 + trace_nodes a + trace_nodes b
  | TS.TOr a b => 2 + trace_nodes a + trace_nodes b
  | TS.TAll _ a => 5 + trace_nodes a
  | TS.TEx a => 7 + trace_nodes a
  end.

Lemma graph_count t : forall w rho z slots anchor,
  N.of_nat (formula_size (HWFormulaCodec.matrix (TG.graph w rho t z) slots anchor)) =
  graph_nodes t.
Proof.
  induction t; intros; cbn [TG.graph graph_nodes HWFormulaCodec.matrix HWFormulaCodec.atom
    bounded_exists And formula_size term_size le ren_term];
    repeat first [rewrite Nat2N.inj_succ | rewrite Nat2N.inj_add]; rewrite ?IHt1, ?IHt2, ?IHt; lia.
Qed.

Theorem trace_count a : forall w rho slots anchor,
  N.of_nat (formula_size (HWFormulaCodec.matrix (TS.flatten w rho a) slots anchor)) =
  trace_nodes a.
Proof.
  induction a; intros; cbn [TS.flatten TS.flatten_atom trace_nodes HWFormulaCodec.matrix
    HWFormulaCodec.atom bounded_forall bounded_exists And Or le formula_size term_size ren_term];
    repeat first [rewrite Nat2N.inj_succ | rewrite Nat2N.inj_add]; rewrite ?graph_count, ?IHa1, ?IHa2, ?IHa; lia.
Qed.

Module CP := ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module Rules := ArithmeticCheckerRules.ArithmeticCheckerRules.
Module PT := ArithmeticProgramTrace.ArithmeticProgramTrace.
Import ListNotations.
Definition checker_trace := PT.trace Rules.program (CP.invoke CP.BottomQuery [EA.Var 0]).
Theorem encoded_C_nodes :
  N.of_nat (formula_size HWFormulaC.encoded_C) = 3 + trace_nodes checker_trace.
Proof.
  change (N.of_nat (S (S (S (formula_size HWFormulaC.encoded_A)))) = 3 + trace_nodes checker_trace).
  rewrite !Nat2N.inj_succ. unfold HWFormulaC.encoded_A, HWFormulaC.CheckArith.A,
    PT.predicate_trace. rewrite trace_count; unfold checker_trace; lia.
Qed.

Module CF := ArithmeticClauseFormula.ArithmeticClauseFormula.
Module HP := ArithmeticHornProofs.ArithmeticHornProofs.
Module TD := ArithmeticTableDigits.ArithmeticTableDigits.

Lemma graph_ren f t : graph_nodes (EA.rename_term f t) = graph_nodes t.
Proof. induction t; cbn [EA.rename_term graph_nodes]; now rewrite ?IHt, ?IHt1, ?IHt2. Qed.

Lemma digit_count T b i x :
  trace_nodes (TD.digit_formula T b i x) =
  359 + graph_nodes T + 4 * graph_nodes b + 2 * graph_nodes i + 2 * graph_nodes x.
Proof.
  cbn [TD.digit_formula trace_nodes graph_nodes]; unfold TD.up3; rewrite !graph_ren; lia.
Qed.

Lemma earlier_count T b i x :
  trace_nodes (CF.earlier T b i x) =
  414 + graph_nodes T + 4 * graph_nodes b + graph_nodes i + 2 * graph_nodes x.
Proof.
  cbn [CF.earlier trace_nodes graph_nodes]; rewrite digit_count;
    unfold EA.shift_term; rewrite !graph_ren; cbn [graph_nodes]; lia.
Qed.

Lemma exists_count n : forall a, trace_nodes (CF.exists_n n a) = 7 * N.of_nat n + trace_nodes a.
Proof. induction n; intros; [reflexivity|]. cbn [CF.exists_n]; rewrite IHn, Nat2N.inj_succ; cbn [trace_nodes]; lia. Qed.

Definition sum_nodes {X} (f : X -> N) := fold_right (fun x total => f x + total) 0.

Lemma conjunction_count {X} (f : X -> TS.trace_formula) (weight : X -> N) xs :
  (forall x, trace_nodes (f x) = weight x) ->
  trace_nodes (CF.conjunction (map f xs)) = 27 + sum_nodes (fun x => 3 + weight x) xs.
Proof.
  intro H; induction xs; [reflexivity|].
  cbn [map CF.conjunction trace_nodes sum_nodes fold_right]; rewrite IHxs, H; lia.
Qed.

Definition guard_nodes g := match g with
  | HP.Equal s t | HP.LessEq s t => 23 + graph_nodes s + graph_nodes t end.

Definition clause_nodes c :=
  440 + 7 * N.of_nat (CF.local_count c) + 2 * graph_nodes (HP.head c) +
  sum_nodes (fun g => 3 + guard_nodes g) (HP.guards c) +
  sum_nodes (fun t => 3 + (432 + 2 * graph_nodes t)) (HP.premises c).

Lemma clause_count c i j k : trace_nodes (CF.clause_formula c (EA.Var i) (EA.Var j) (EA.Var k)) =
  clause_nodes c.
Proof.
  unfold CF.clause_formula. rewrite exists_count. cbn [CF.clause_body CF.up EA.rename_term trace_nodes].
  rewrite digit_count, (conjunction_count HP.constraint_formula guard_nodes)
    by (intros []; reflexivity).
  rewrite (conjunction_count _ (fun t => 432 + 2 * graph_nodes t)).
  - cbn [graph_nodes]; unfold clause_nodes; lia.
  - intro x; rewrite earlier_count; cbn [graph_nodes]; lia.
Qed.

Lemma program_count cs i j k :
  trace_nodes (CF.program_formula cs (EA.Var i) (EA.Var j) (EA.Var k)) =
  4 + sum_nodes (fun c => 2 + clause_nodes c) cs.
Proof.
  induction cs; [reflexivity|].
  cbn [CF.program_formula trace_nodes sum_nodes fold_right]; rewrite IHcs, clause_count; lia.
Qed.

Lemma whole_count cs x : 3 + trace_nodes (PT.trace cs x) =
  499 + sum_nodes (fun c => 2 + clause_nodes c) cs + 2 * graph_nodes x.
Proof.
  cbn [PT.trace trace_nodes graph_nodes]; rewrite earlier_count, program_count.
  unfold TD.up3; rewrite graph_ren; cbn [graph_nodes]; lia.
Qed.

Definition checker_nodes := 499 + sum_nodes (fun c => 2 + clause_nodes c) Rules.program
  + 2 * graph_nodes (CP.invoke CP.BottomQuery [EA.Var 0]).

Theorem checker_nodes_correct : N.of_nat (formula_size HWFormulaC.encoded_C) = checker_nodes.
Proof. rewrite encoded_C_nodes; apply whole_count. Qed.

Theorem encoded_C_size : N.of_nat (formula_size HWFormulaC.encoded_C) = 340759120.
Proof. rewrite checker_nodes_correct; vm_compute; reflexivity. Qed.

Print Assumptions encoded_C_size.
