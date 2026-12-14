(** Internal EA bounds for a term with bounded exponential and polynomial depth. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Ltac2 Require Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticExponentialSlack
 ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticTermTowerBounds
 ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticTowerFixedIteration.
Module ArithmeticDevelopedTermCost.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Notation advance := ArithmeticTowerFixedIteration.advance.
Local Notation num := ArithmeticTreeCodes.numeral.

(* Take the maximum nesting of Exp and, separately, the maximum number of
   Succ, Add and Mul nodes along a path. *)
Local Definition binary_cost (a b : nat * nat) :=
  (Nat.max (fst a) (fst b), S (Nat.max (snd a) (snd b))).
Local Definition successor_cost (a : nat * nat) := (fst a, S (snd a)).
Local Definition exponent_cost (a : nat * nat) := (S (fst a), snd a).
Fixpoint profile t : nat * nat :=
  match t with
  | Var _ | Zero => (0, 0)
  | Succ x => successor_cost (profile x)
  | Add x y | Mul x y => binary_cost (profile x) (profile y)
  | Exp x => exponent_cost (profile x)
  end.

Local Lemma strict_iter k G x : derives G (Le (Succ (iterate k x)) (iterate k (Succ x))).
Proof.
  induction k; [apply reflexive|]. cbn [iterate].
  eapply transitive; [apply ArithmeticExponentialSlack.exponential_step | apply ArithmeticExponentLaws.monotone, IHk].
Qed.

Local Lemma sum_step k G x :
  let y := iterate (S k) x in derives G (Le (Add y y) (iterate (S k) (Succ x))).
Proof.
  cbn [iterate]. eapply left_equality; [apply arithmetic, exponent_successor|].
  apply ArithmeticExponentLaws.monotone, strict_iter.
Qed.
Local Lemma square_step k G x :
  let y := iterate (S (S k)) x in derives G (Le (Mul y y) (iterate (S (S k)) (Succ x))).
Proof.
  cbn [iterate]. eapply left_equality; [apply ArithmeticExponentLaws.sum|].
  apply ArithmeticExponentLaws.monotone, sum_step.
Qed.
Local Lemma advance_rows p q (pq : p <= q) G w : derives G (Le (advance p w) (advance q w)).
Proof.
  eapply left_equality; [apply ArithmeticEquality.symmetry, ArithmeticTowerFixedIteration.advance_add|].
  eapply right_equality; [apply ArithmeticEquality.symmetry, ArithmeticTowerFixedIteration.advance_add|].
  apply ArithmeticAdditionOrder.monotone; [apply reflexive | apply ArithmeticNumeralDeductions.order, pq].
Qed.

Local Definition bound dp w := iterate (S (S (fst dp))) (advance (snd dp) w).
Local Lemma widen d e p q w G (D : d <= e) (P : p <= q) :
  derives G (Le (bound (d, p) w) (bound (e, q) w)).
Proof.
  unfold bound; cbn [fst snd]. eapply transitive; [apply monotone, advance_rows; exact P|].
  apply height_monotone; lia.
Qed.
Local Lemma binary_step G w a b x y (X : derives G (Le x (bound a w))) (Y : derives G (Le y (bound b w))) :
  derives G (Le (Add x y) (bound (binary_cost a b) w)) *
  derives G (Le (Mul x y) (bound (binary_cost a b) w)).
Proof.
  destruct a as [d p], b as [e q].
  pose (m := bound (Nat.max d e, Nat.max p q) w).
  assert (L : derives G (Le x m)) by (eapply transitive; [exact X | apply widen; apply Nat.le_max_l]).
  assert (R : derives G (Le y m)) by (eapply transitive; [exact Y | apply widen; apply Nat.le_max_r]).
  split; eapply transitive.
  - apply ArithmeticAdditionOrder.monotone; [exact L | exact R].
  - apply (sum_step (S (Nat.max d e))).
  - apply ArithmeticProductComparison.monotone; [exact L | exact R].
  - apply (square_step (Nat.max d e)).
Qed.

Local Lemma evaluate t G f w (H : forall i, derives G (Le (f i) w)) :
  derives G (Le (subst_term f t) (bound (profile t) w)).
Proof.
  induction t; cbn [subst_term profile].
  - eapply transitive; [apply H | apply (increasing 2)].
  - apply zero.
  - eapply transitive; [apply ArithmeticSuccessorDeductions.successor_monotone; exact IHt|].
   apply (strict_iter (S (S (fst (profile t))))).
  - exact (fst (binary_step G w _ _ _ _ IHt1 IHt2)).
  - exact (snd (binary_step G w _ _ _ _ IHt1 IHt2)).
  - apply ArithmeticExponentLaws.monotone, IHt.
Qed.

Local Lemma four_zero G : derives G (Eq (iterate 4 Zero) (num 16)).
Proof.
  assert (P : forall k n, derives G (Eq (iterate k Zero) (num n)) ->
   derives G (Eq (iterate (S k) Zero) (num (2^n)))).
  { intros k n E; eapply ArithmeticEquality.transitivity; [apply ArithmeticEquality.exponential; exact E | apply ArithmeticNumeralExponent.power]. }
  exact (P 3 4 (P 2 2 (P 1 1 (P 0 0 (eq_reflexivity G Zero))))).
Qed.
Local Lemma pad G w p (small : p <= 256) : derives G (Le (num p) (iterate 5 w)).
Proof.
  eapply transitive; [apply (ArithmeticNumeralDeductions.order 256 p small)|].
  eapply left_equality; [apply (ArithmeticNumeralExponent.power 8)|].
  apply ArithmeticExponentLaws.monotone. eapply transitive; [apply (ArithmeticNumeralDeductions.order 16 8 ltac:(lia)) |].
  eapply left_equality; [apply four_zero | apply (monotone 4), zero].
Qed.
Local Lemma paid_poly G w p (P : p <= 256) : derives G (Le (advance p w) (iterate 6 w)).
Proof.
  eapply left_equality; [apply ArithmeticEquality.symmetry, ArithmeticTowerFixedIteration.advance_add|].
  eapply transitive with (t:=Add (iterate 5 w) (iterate 5 w)).
  - apply ArithmeticAdditionOrder.monotone; [apply increasing | apply pad; exact P].
  - eapply left_equality; [apply arithmetic, exponent_successor|].
    apply ArithmeticExponentLaws.monotone, ArithmeticExponentLaws.lower.
Qed.

(** At two initial exponent levels, advancing the base by one pays for
    a sum or a product. Six rows above w absorb up to 256 such advances. *)
Theorem expression_bound t d p (cost : profile t = (d, p)) (polynomial_depth : p <= 256) G f w
  (inputs : forall i, derives G (Le (f i) w)) :
  derives G (Le (subst_term f t) (iterate (d + 8) w)).
Proof.
  pose proof (evaluate t G f w inputs) as value. rewrite cost in value.
  eapply transitive; [exact value |]. unfold bound; cbn [fst snd].
  replace (d + 8) with (S (S d) + 6) by lia.
  rewrite iterate_add. apply monotone, paid_poly, polynomial_depth.
Qed.

(* Shared subterms in the arithmetic carriers can occur many times in the
   expanded tree. Cache each constructor equality once in the proof context. *)
Import Ltac2.Ltac2.
Local Ltac2 rec measure (t : constr) cache :=
  match List.assoc_opt Constr.equal t (cache.(contents)) with
  | Some proof => proof
  | None =>
    let binary x y :=
      let px := measure x cache in
      let py := measure y cache in
      constr:(f_equal2 binary_cost $px $py) in
    let node := eval hnf in $t in
    let proof := lazy_match! node with
      | Var ?i => constr:(eq_refl : profile (Var $i) = (0, 0))
      | Zero => constr:(eq_refl : profile Zero = (0, 0))
      | Succ ?x => let p := measure x cache in constr:(f_equal successor_cost $p)
      | Exp ?x => let p := measure x cache in constr:(f_equal exponent_cost $p)
      | Add ?x ?y => binary x y
      | Mul ?x ?y => binary x y
      end in
    let value := lazy_match! Constr.type proof with
      | _ = ?v => eval vm_compute in $v end in
    let name := Fresh.in_goal @profile_step in
    Std.pose (Some name) constr:(($proof : profile $t = $value));
    let result := Control.hyp name in
    cache.(contents) := (t, result) :: cache.(contents); result
  end.
Ltac2 certify () := lazy_match! goal with
  | [|- profile ?t = _] => let proof := measure t {contents := []} in exact $proof
  end.
End ArithmeticDevelopedTermCost.
Print Assumptions ArithmeticDevelopedTermCost.expression_bound.
