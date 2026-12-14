(** The countable stock of coordinate functions includes bounded least
    counterexample search and the tower function. Membership in the model
    will impose a separate growth condition on these functions. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith PArith.Pnat Lists.List Bool.Bool Lia.
From Hw Require Import BinaryCodec SyntaxCodec Syntax Theories ArithmeticSemantics
  TraceFormulas SuperexponentialCut HSetSemantics.
From Pi1Models Require Filter.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition test (p : formula) (rho : valuation) : bool.
Proof.
 destruct (Bool.bool_dec (boundedb p) true) as [b|b].
 - destruct (@bounded_formula_denote_dec p (@boundedb_sound p b) rho); [exact true|exact false].
 - exact false.
Defined.
Lemma test_spec p (bp : bounded p) rho : test p rho = true <-> formula_denote rho p.
Proof.
 unfold test; destruct Bool.bool_dec as [b|b]; [|exfalso; apply b,boundedb_complete,bp].
 destruct (@bounded_formula_denote_dec p (@boundedb_sound p b) rho); intuition discriminate.
Qed.

Fixpoint first_bad (t : nat -> bool) b : option nat :=
 match b with
 | 0 => if t 0 then None else Some 0
 | S n => match first_bad t n with
          | Some j => Some j | None => if t (S n) then None else Some (S n) end
 end.
Lemma first_spec t b :
 match first_bad t b with
 | None => forall j, j <= b -> t j = true
 | Some j => j <= b /\ t j = false /\ forall k, k < j -> t k = true end.
Proof.
 induction b as [|b ih]; cbn [first_bad].
 - destruct (t 0) eqn:e; [intros j h; replace j with 0 by lia; exact e|repeat split; auto; lia].
 - destruct (first_bad t b) as [j|]; [intuition lia|].
   destruct (t (S b)) eqn:e.
   + intros k h; destruct (Nat.eq_dec k (S b)); [congruence|apply ih; lia].
   + repeat split; auto; intros; apply ih; lia.
Qed.

Definition witness p rho b :=
 match first_bad (fun j => test p (extend_valuation (N.of_nat j) rho)) (N.to_nat b) with
 | Some j => N.of_nat j | None => 0%N end.
Lemma witness_bound p rho b : (witness p rho b <= b)%N.
Proof.
 unfold witness; generalize (first_spec (fun j => test p (extend_valuation (N.of_nat j) rho)) (N.to_nat b)).
 destruct first_bad; intros; lia.
Qed.
Lemma witness_spec p (bp : bounded p) rho b :
 (exists x, (x <= b)%N /\ ~formula_denote (extend_valuation x rho) p) ->
 let j := witness p rho b in
 ~formula_denote (extend_valuation j rho) p /\
 forall x, (x < j)%N -> formula_denote (extend_valuation x rho) p.
Proof.
 intros [x [xb bad]]; unfold witness.
 generalize (first_spec (fun j => test p (extend_valuation (N.of_nat j) rho)) (N.to_nat b)).
 destruct first_bad as [j|].
 - intros [_ [no least]]; split.
   + intro holds; apply (test_spec p bp) in holds; congruence.
   + intros y yj; specialize (least (N.to_nat y) ltac:(lia)); rewrite N2Nat.id in least.
     now apply (test_spec p bp).
 - intro all; specialize (all (N.to_nat x) ltac:(lia)); rewrite N2Nat.id in all.
   exfalso; apply bad; now apply (test_spec p bp).
Qed.

(** Encoded syntax is also a countable supply of names for streams. Lists
    carry finite environments of first-order formulas. *)
Definition scalar := hd 0%N.
Fixpoint eval (c : code_tree) (i : nat) : list N :=
 match c with
 | Atom 0 => [N.of_nat i]
 | Atom (S k) => [N.of_nat k]
 | Fork (Atom op) a =>
   let x := scalar (eval a i) in
   [match op with 0 => N.succ x | 1 => (2^x)%N | 2 => superexp_value (N.to_nat x)
    | 3 => N.pred x | _ => N.div2 x end]
 | Fork (Fork (Atom op) a) b =>
   let x := scalar (eval a i) in let y := scalar (eval b i) in
   match op with
   | 0 => [(x+y)%N] | 1 => [(x*y)%N] | 2 => [(x-y)%N] | _ => x :: eval b i end
 | Fork (Fork (Fork (Atom op) syntax) cap) env =>
   let rho := fun j => nth j (eval env i) 0%N in
   match dec_formula syntax with
   | Some p => [match op with 0 => if test p rho then 1%N else 0%N
                | _ => witness p rho (scalar (eval cap i)) end]
   | None => [] end
 | _ => [] end.

Definition value c i := scalar (eval c i).
Definition const k := Atom (S k).
Definition un op a := Fork (Atom op) a.
Definition bin op a b := Fork (Fork (Atom op) a) b.
Definition query op p cap env := Fork (Fork (Fork (Atom op) (enc_formula p)) cap) env.

Fixpoint width_t t := match t with
 | Var i => S i | Fn0 _ => 0 | Fn1 _ a => width_t a
 | Fn2 _ a b => Nat.max (width_t a) (width_t b) end.
Fixpoint width p := match p with
 | Eq a b | Rel2 _ a b => Nat.max (width_t a) (width_t b)
 | Rel1 _ a => width_t a | Rel3 _ a b c => Nat.max (width_t a) (Nat.max (width_t b) (width_t c))
 | Imp a b => Nat.max (width a) (width b) | Not a | All a => width a end.
Lemma term_local t v w :
 (forall j, j < width_t t -> v j = w j) -> term_denote v t = term_denote w t.
Proof. induction t; cbn; intros h; f_equal; auto; [apply IHt1|apply IHt2]; intros; apply h; lia. Qed.
Lemma local p : forall v w, (forall j, j < width p -> v j = w j) ->
 formula_denote v p <-> formula_denote w p.
Proof.
 induction p as [a b|r a|r a b|r a b c|p ih q jh|p ih|p ih]; intros v w agree;
 cbn [width] in agree; cbn [formula_denote].
 - rewrite (term_local a v w), (term_local b v w) by (intros; apply agree; lia); reflexivity.
 - reflexivity.
 - rewrite (term_local a v w), (term_local b v w) by (intros; apply agree; lia); reflexivity.
 - reflexivity.
 - rewrite (ih v w), (jh v w) by (intros; apply agree; lia); reflexivity.
 - now rewrite (ih v w agree).
 - assert (same : forall x j, j < width p -> extend_valuation x v j = extend_valuation x w j).
   { intros x [|j] hj; cbn; auto; apply agree; lia. }
   split; intros h x; [apply (proj1 (ih _ _ (same x)))|apply (proj2 (ih _ _ (same x)))]; apply h.
Qed.

Fixpoint snapshot (k : nat) (rho : nat -> code_tree) :=
 match k with 0 => const 0 | S n => bin 3 (rho 0) (snapshot n (fun j => rho (S j))) end.
Lemma snapshot_get k rho i : forall j, j < k ->
 nth j (eval (snapshot k rho) i) 0%N = value (rho j) i.
Proof. revert rho; induction k; intros rho [|j] h; try lia; [reflexivity|apply (IHk (fun j => rho (S j))); lia]. Qed.

Definition coords rho i : valuation := fun j => value (rho j) i.
Definition truth rho p i := formula_denote (coords rho i) p.
Definition tests n i :=
 match decode_code (Pos.of_nat n) with Some c => value c i = 1%N | None => True end.
Definition large := Filter.large tests.
Lemma decided (classic : h_classical) p (bp : bounded p) rho :
 large (truth rho p) \/ large (fun i => ~truth rho p i).
Proof.
 pose (c := query 0 p (const 0) (snapshot (width p) rho)).
 assert (iff_at : forall i, tests (Pos.to_nat (tree_code c)) i <-> truth rho p i).
 { intro i; unfold tests; rewrite Pos2Nat.id, tree_code_roundtrip.
   unfold c,query,value; cbn [eval]; rewrite formula_decode_encode.
   unfold scalar; cbn [hd]; unfold truth.
   rewrite <- (local p (fun j => nth j (eval (snapshot (width p) rho) i) 0%N) (coords rho i))
     by (intros; apply snapshot_get; assumption).
   rewrite <- (test_spec p bp); destruct (test p _); intuition discriminate. }
 destruct (Filter.decide tests classic (Pos.to_nat (tree_code c))) as [yes|no].
 - left; eapply Filter.map; [intro i; apply iff_at|exact yes].
 - right; exact (Filter.map tests _ _ (fun i h hit => h (proj2 (iff_at i) hit)) no).
Qed.

