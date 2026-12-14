(** Compile predicate matrix constructors to Hw's syntax plans. The finite
    environment may rename or identify slots. All lookups in the theorem
    are in range, including the extra slot that spells false. *)
From Stdlib Require Import Lists.List Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas.
Require Import HwSharingCore.
From PTSHw Require HWFormulaCodec HWFormulaC.
Import ListNotations.
Module EA := HWFormulaCodec.EA.
Module Scope := HWFormulaCodec.Scope.

Definition atom_plan a := match a with
  | EA.PEq i j => CTS_Eq i j
  | EA.PZero i => CTS_Rel1 0 i
  | EA.PLe i j => CTS_Rel2 0 i j
  | EA.PSucc i j => CTS_Rel2 1 i j
  | EA.PExp i j => CTS_Rel2 2 i j
  | EA.PAdd i j k => CTS_Rel3 0 i j k
  | EA.PMul i j k => CTS_Rel3 1 i j k end.

Definition guard b := CTS_Rel2 0 0 (S b).
Fixpoint matrix_plan (p : EA.pformula) (anchor : nat) : cts_plan :=
  match p with
  | EA.Atom a => atom_plan a
  | EA.PBot => CTS_Not (CTS_Eq anchor anchor)
  | EA.PImp p q => CTS_Imp (matrix_plan p anchor) (matrix_plan q anchor)
  | EA.PAnd p q => CTS_Not (CTS_Imp (matrix_plan p anchor) (CTS_Not (matrix_plan q anchor)))
  | EA.POr p q => CTS_Imp (CTS_Not (matrix_plan p anchor)) (matrix_plan q anchor)
  | EA.PAll b p => CTS_All (CTS_Imp (guard b) (matrix_plan p (S anchor)))
  | EA.PEx b p => CTS_Not (CTS_All (CTS_Imp (guard b) (CTS_Not (matrix_plan p (S anchor)))))
  end.

Definition agrees n (env : list nat) slot :=
  forall i, i < n -> nth_error env i = Some (slot i).

Lemma lookup n env slot (h : agrees n env slot) i : i < n -> nth i env 0 = slot i.
Proof. intro bound; exact (nth_error_nth _ _ 0 (h i bound)). Qed.

Lemma under_agrees n env slot : agrees n env slot ->
  agrees (S n) (cts_under env) (up_ren slot).
Proof.
  intros h [|i] hi; [reflexivity|]. unfold cts_under; cbn [nth_error up_ren].
  rewrite nth_error_map, h by lia. reflexivity.
Qed.

Theorem matrix_exact p : forall n env slot anchor, Scope.predicate_scope n p ->
  agrees n env slot -> anchor < n ->
  cts_expand env (matrix_plan p anchor) = HWFormulaCodec.matrix p slot (slot anchor).
Proof.
  induction p as [a| |a Ia b Ib|a Ia b Ib|a Ia b Ib|b a Ia|b a Ia];
    intros n env slot anchor scope h ha; cbn [Scope.predicate_scope] in scope;
    cbn [matrix_plan cts_expand HWFormulaCodec.matrix].
  - destruct a; cbn [Scope.atom_scope] in scope;
      cbn [atom_plan cts_expand HWFormulaCodec.atom le]; unfold cts_variable;
      rewrite !(lookup n env slot h) by lia; reflexivity.
  - unfold cts_variable; now rewrite (lookup n env slot h _ ha).
  - destruct scope; now rewrite (Ia n env slot), (Ib n env slot).
  - destruct scope; now rewrite (Ia n env slot), (Ib n env slot).
  - destruct scope; now rewrite (Ia n env slot), (Ib n env slot).
  - destruct scope as [hb hs]. pose proof (under_agrees _ _ _ h) as lifted.
    rewrite (Ia (S n) _ _ _ hs lifted) by lia.
    cbn [guard cts_expand bounded_forall le ren_term]; unfold cts_variable.
    rewrite (lookup _ _ _ lifted (S b)) by lia. reflexivity.
  - destruct scope as [hb hs]. pose proof (under_agrees _ _ _ h) as lifted.
    rewrite (Ia (S n) _ _ _ hs lifted) by lia.
    cbn [guard cts_expand bounded_exists le ren_term]; unfold cts_variable.
    rewrite (lookup _ _ _ lifted (S b)) by lia. reflexivity.
Qed.

Lemma application_exact p n env args slot anchor :
  Scope.predicate_scope n p ->
  (forall i, i < n -> exists j, nth_error args i = Some j /\ nth_error env j = Some (slot i)) ->
  anchor < n ->
  cts_expand env (CTS_Apply args (matrix_plan p anchor)) =
    HWFormulaCodec.matrix p slot (slot anchor).
Proof.
  intros scope routed ha; apply (matrix_exact p n); [exact scope| |exact ha].
  intros i hi; destruct (routed i hi) as [j [arg value]].
  unfold cts_arguments; rewrite nth_error_map, arg; cbn.
  now rewrite (nth_error_nth _ _ 0 value).
Qed.

Definition sentence_plan p := CTS_All (CTS_All (CTS_Not (matrix_plan p 0))).

Lemma sentence_exact p : Scope.predicate_scope 2 p ->
  cts_expand [] (sentence_plan p) = All (All (Not (HWFormulaCodec.matrix p (fun i => i) 0))).
Proof.
  intro scope; cbn [sentence_plan cts_expand]; f_equal; f_equal; f_equal.
  apply (matrix_exact p 2 _ (fun i => i)); [exact scope| |lia].
  intros [|[|i]] hi; try reflexivity; lia.
Qed.

Definition checker_plan := sentence_plan HWFormulaC.CheckArith.A.
Theorem checker_exact : cts_expand [] checker_plan = HWFormulaC.encoded_C.
Proof. exact (sentence_exact _ HWFormulaC.CheckArith.A_scope). Qed.
Theorem checker_matches : cts_matches [] checker_plan HWFormulaC.encoded_C = true.
Proof. apply cts_matches_exact, checker_exact. Qed.
Lemma closed_from_guard p : pi1_pred_sentenceb p = true -> closed p = true.
Proof.
  unfold pi1_pred_sentenceb; intro valid.
  apply Bool.andb_true_iff in valid as [valid _].
  now apply Bool.andb_true_iff in valid as [_ valid].
Qed.
Theorem checker_closed : closed (cts_expand [] checker_plan) = true.
Proof.
  exact (eq_ind_r (fun p => closed p = true)
    (closed_from_guard _ HWFormulaC.encoded_C_guard) checker_exact).
Qed.
Print Assumptions checker_exact.
Print Assumptions checker_matches.
Print Assumptions checker_closed.
Print Assumptions application_exact.
