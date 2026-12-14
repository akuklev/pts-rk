(** Bounded truth and induction in the cut. For a failed bounded universal,
    the first failed instance is itself a named element below the bound. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import BinaryCodec SyntaxCodec Syntax Theories ArithmeticSemantics
  EARelationalSemantics EARelationalModelLaws HSetSemantics.
From Pi1Models Require Import Arithmetic Streams.
From Pi1Models Require Filter.
From Pi1Reflection Require Predicate.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition names (rho : er_valuation model) j := proj1_sig (rho j).
Definition env (rho : er_valuation model) i := coords (names rho) i.
Definition holds rho p i := formula_denote (env rho i) p.
Lemma split_test (classic : h_classical) rho p (bp : bounded p) :
 large (holds rho p) \/ large (fun i => ~ holds rho p i).
Proof. exact (decided classic p bp (names rho)). Qed.
Lemma disjoint (classic : h_classical) (P : nat -> Prop) : large P -> ~large (fun i => ~P i).
Proof.
 intros hp hn; apply (Filter.proper tests classic).
 exact (Filter.join tests _ _ _ (fun i a b => b a) hp hn).
Qed.

Fixpoint interpret (rho : er_valuation model) t : carrier :=
 match t with Var j => rho j | Fn0 _ => number 0
 | Fn1 f a => unary f (interpret rho a)
 | Fn2 f a b => binary f (interpret rho a) (interpret rho b) end.
Lemma term_row rho t : er_term_denote model rho t (interpret rho t).
Proof.
 induction t; cbn [interpret].
 - apply er_var_eval,algebra.
 - apply Filter.all; reflexivity.
 - eapply er_fn1_eval; [exact IHt|]; destruct n; apply Filter.all; reflexivity.
 - eapply er_fn2_eval; [exact IHt1|exact IHt2|]; destruct n; apply Filter.all; reflexivity.
Qed.
Lemma term_value rho t (wf : term_wf TEA t = true) i :
 val (interpret rho t) i = term_denote (env rho i) t.
Proof.
 induction t as [j|f|[|[|f]] a ih|[|[|f]] a ih b jh]; cbn in wf; try discriminate;
 cbn [term_denote arithmetic_fn1 arithmetic_fn2 interpret]; try reflexivity;
 try apply andb_true_iff in wf as [wa wb];
 unfold val,unary,binary,value,one_op,two_op,un,bin in *; cbn [proj1_sig Nat.eqb eval] in *;
 unfold scalar in *; cbn [List.hd] in *; rewrite ?ih,?jh by assumption; reflexivity.
Qed.
Lemma eq_truth rho a b (wa : term_wf TEA a = true) (wb : term_wf TEA b = true) :
 er_formula_denote model rho (Eq a b) <-> large (holds rho (Eq a b)).
Proof.
 rewrite (er_eq_values model algebra rho a b _ _ (term_row rho a) (term_row rho b)).
 cbn [model er_equality].
 split; apply Filter.map; intro i; unfold holds; cbn [formula_denote];
 rewrite !term_value by assumption; auto.
Qed.
Lemma le_truth rho a b (wa : term_wf TEA a = true) (wb : term_wf TEA b = true) :
 er_formula_denote model rho (le a b) <-> large (holds rho (le a b)).
Proof.
 rewrite (er_le_values model algebra rho a b _ _ (term_row rho a) (term_row rho b)).
 cbn [model er_order].
 split; apply Filter.map; intro i; unfold holds; cbn [le formula_denote]; rewrite !term_value by assumption; auto.
Qed.

Definition first_name rho p (cap : carrier) :=
 query 1 p (proj1_sig cap) (snapshot (width p) (names rho)).
Definition params rho p i : valuation :=
 fun j => List.nth j (eval (snapshot (width p) (names rho)) i) 0%N.
Lemma first_value rho p cap i : value (first_name rho p cap) i = witness p (params rho p i) (val cap i).
Proof. unfold first_name,query,value; cbn [eval]; now rewrite formula_decode_encode. Qed.
Definition first (rho : er_valuation model) (p : formula) (cap : carrier) : carrier.
Proof.
 refine (exist _ (first_name rho p cap) (below _ _ (proj2_sig cap) _)).
 apply Filter.all; intro i; rewrite first_value; apply witness_bound.
Defined.
Lemma param_agreement p rho i y :
 formula_denote (extend_valuation y (params rho p i)) p <->
 formula_denote (extend_valuation y (env rho i)) p.
Proof.
 apply local; intros [|k] h; [reflexivity|]; apply snapshot_get; lia.
Qed.
Lemma first_fits rho p cap i : (val (first rho p cap) i <= val cap i)%N.
Proof. unfold first,val at 1; cbn [proj1_sig]; rewrite first_value; apply witness_bound. Qed.
Lemma first_fails rho p cap (bp : bounded p) i :
 (exists y, (y <= val cap i)%N /\ ~formula_denote (extend_valuation y (env rho i)) p) ->
 let j := val (first rho p cap) i in
 ~formula_denote (extend_valuation j (env rho i)) p /\
 forall x, (x < j)%N -> formula_denote (extend_valuation x (env rho i)) p.
Proof.
 intros [y [bound bad]]; change (val (first rho p cap) i) with (value (first_name rho p cap) i); rewrite first_value.
 destruct (witness_spec p bp (params rho p i) (val cap i)) as [no least].
 - exists y; split; [exact bound|]; rewrite param_agreement; exact bad.
 - split; [rewrite <-param_agreement; exact no|]; intros; apply param_agreement,least; assumption.
Qed.

Lemma extend_at rho x i p : holds (er_extend model x rho) p i <->
 formula_denote (extend_valuation (val x i) (env rho i)) p.
Proof. apply formula_denote_ext; intros [|j]; reflexivity. Qed.

Theorem transfer (classic : h_classical) p (bp : bounded p) :
 forall rho, formula_wf TEA p = true ->
 er_formula_denote model rho p <-> large (holds rho p).
Proof.
 induction bp as [a b|r a|r a b|r a b c|p bp ih|p q bp ih bq jh|t p unused bp ih]; intros rho wf.
 - apply andb_true_iff in wf as [wa wb]; exact (eq_truth rho a b wa wb).
 - discriminate.
 - destruct r; [|discriminate]; apply andb_true_iff in wf as [wa wb]; exact (le_truth rho a b wa wb).
 - discriminate.
 - cbn [er_formula_denote]; rewrite ih by exact wf; split.
   + intros no; destruct (split_test classic rho p bp); tauto.
   + intros neg pos; exact (disjoint classic _ pos neg).
 - apply andb_true_iff in wf as [wp wq]; cbn [er_formula_denote]; rewrite ih,jh by assumption.
   split.
   + intros imp; destruct (split_test classic rho p bp) as [yes|no].
     * specialize (imp yes); unfold holds; cbn [formula_denote]; exact (Filter.map tests _ _ (fun i h _ => h) imp).
     * exact (Filter.map tests _ _ (fun i h hit => False_rect _ (h hit)) no).
   + intros all hp; exact (Filter.join tests _ _ _ (fun i f x => f x) all hp).
 - apply andb_true_iff in wf as [wt wp]; cbn in wt.
   pose (cap := interpret (er_extend model (number 0) rho) t).
   assert (bound : forall x i, term_denote (extend_valuation x (env rho i)) t = val cap i).
   { intros x i; unfold cap; rewrite term_value by exact wt.
     rewrite (Pi1Reflection.Predicate.independent t unused (env rho i) x 0%N).
     apply term_denote_ext; intros [|j]; reflexivity. }
   split.
   + intros all; destruct (split_test classic rho _ (@B_All t p unused bp)) as [yes|no]; [exact yes|].
     pose (x := first rho p cap).
     assert (range : er_formula_denote model (er_extend model x rho) (le (Var 0) t)).
     { apply le_truth; [reflexivity|exact wt|]; apply Filter.all; intro i.
       apply (proj2 (extend_at rho x i _)); cbn [le formula_denote term_denote]; rewrite bound; apply first_fits. }
     pose proof (proj1 (ih _ wp) (all x range)) as positive.
     exfalso; apply (Filter.proper tests classic); refine (Filter.join tests _ _ _ _ no positive).
     intros i neg pos; apply (proj1 (extend_at rho x i p)) in pos.
     destruct (first_fails rho p cap bp i) as [reject _]; [|exact (reject pos)].
     apply classic; intro none; apply neg; intros y hy; apply classic; intro bad.
     apply none; exists y; split; [rewrite <- (bound y i); exact hy|exact bad].
   + intros all x range; apply (proj2 (ih _ wp)).
     apply (proj1 (le_truth _ (Var 0) t eq_refl wt)) in range.
     refine (Filter.join tests _ _ _ _ all range); intros i h lt.
     apply (proj2 (extend_at rho x i p)); apply h; exact (proj1 (extend_at rho x i (le (Var 0) t)) lt).
Qed.

