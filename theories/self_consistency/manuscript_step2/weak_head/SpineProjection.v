(** Extract the left-spine projection from an actual native six-rule tree.
    The packed digits satisfy the literal bounded formula used by the EA
    induction. This is standard agreement of the projection. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTableDigits ArithmeticTreeCodes
  ArithmeticBoundedDigits ElementaryArithmeticSyntax ArithmeticInductionSyntax.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation SpineGradesEA.

Inductive spine : nat -> Type :=
| leaf g : spine g
| conversion {g} : spine g -> spine g
| call a b : spine (rank a b) -> spine b.

Fixpoint project {n G s T g} (D : @judgment n G s T g) : spine g :=
  match D with
  | ax_var G i => leaf (grade G i)
  | ax_sort _ _ | ax_product _ _ _ _ _ => leaf 0
  | intro_abs _ a b _ _ _ _ => leaf (rank a b)
  | elim_app _ a b _ _ _ _ F _ => call a b (project F)
  | convert J _ => conversion (project J)
  end.

Fixpoint length {g} (p : spine g) : nat :=
  match p with leaf _ => 0 | conversion q | call _ _ q => S (length q) end.

Fixpoint grade_at {g} (p : spine g) i : nat :=
  match p with
  | leaf d => d
  | @conversion d q => if i <=? length q then grade_at q i else d
  | call _ b q => if i <=? length q then grade_at q i else b
  end.
Fixpoint flag_at {g} (p : spine g) i : nat :=
  match p with
  | leaf _ => 0
  | conversion q => if i <? length q then flag_at q i else 0
  | call _ _ q => if i <? length q then flag_at q i else 1
  end.

Lemma last_grade g (p : spine g) : grade_at p (length p) = g.
Proof.
  destruct p; cbn [grade_at length]; try reflexivity;
    replace (S (length p) <=? length p) with false by (symmetry; apply Nat.leb_gt; lia); reflexivity.
Qed.

Lemma adjacent g (p : spine g) i : i < length p ->
  (flag_at p i = 0 /\ grade_at p i = grade_at p (S i)) \/
  (flag_at p i = 1 /\ 0 < grade_at p i).
Proof.
  induction p; cbn [length]; intro bound; try lia.
  all: cbn [grade_at flag_at]; destruct (i <? length p) eqn:L.
  all: try solve [apply Nat.ltb_lt in L;
    replace (i <=? length p) with true by (symmetry; apply Nat.leb_le; lia);
    replace (S i <=? length p) with true by (symmetry; apply Nat.leb_le; lia);
    auto].
  all: apply Nat.ltb_ge in L; assert (i = length p) by lia; subst i;
    rewrite Nat.leb_refl, last_grade;
    replace (S (length p) <=? length p) with false by (symmetry; apply Nat.leb_gt; lia).
  - left; auto.
  - right; unfold rank; lia.
Qed.

Import ListNotations ArithmeticTableDigits.ArithmeticTableDigits
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ArithmeticTreeCodes.ArithmeticTreeCodes.

Definition values (f : nat -> nat) k := map f (seq 0 k).
Lemma value_at f k i : i < k -> nth i (values f k) 0 = f i.
Proof.
  intro H; unfold values; rewrite (@nth_indep nat _ _ 0 (f 0)) by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia; reflexivity.
Qed.

Definition width {g} (p : spine g) :=
  S (fold_right Nat.max 0 (values (grade_at p) (S (length p)) ++ values (flag_at p) (length p))).
Definition grade_table {g} (p : spine g) :=
  pack (2^width p) (values (grade_at p) (S (length p))).
Definition flag_table {g} (p : spine g) :=
  pack (2^width p) (values (flag_at p) (length p)).

Lemma entry_fits xs x : In x xs -> x < 2^(S (fold_right Nat.max 0 xs)).
Proof.
  assert (bound : forall ys, In x ys -> x <= fold_right Nat.max 0 ys).
  { induction ys; simpl; [tauto|intros [<-|H]; [lia|specialize (IHys H); lia]]. }
  assert (power : forall d, d < 2^S d) by (induction d; cbn [Nat.pow] in *; lia).
  intro H; specialize (bound _ H); specialize (power (fold_right Nat.max 0 xs)); lia.
Qed.

Lemma packed_value w f k i : i < k -> Forall (fun x => x < 2^w) (values f k) ->
  digit (pack (2^w) (values f k)) w i = f i.
Proof.
  intros I fits. assert (j : i < List.length (values f k)) by (unfold values; rewrite length_map, length_seq; lia).
  destruct (packed_digit _ _ i (power_positive w) fits j) as [q [r [z [H [R Q]]]]].
  apply digit_relation_exact; exists q,r,z; rewrite Nat.pow_mul_r.
  rewrite (value_at _ _ _ I) in Q. repeat split; auto.
  rewrite <- (value_at f k i I); exact (proj1 (Forall_forall _ _) fits _ (@nth_In nat i _ 0 j)).
Qed.

Lemma packed_grades g (p : spine g) i : i <= length p -> digit (grade_table p) (width p) i = grade_at p i.
Proof.
  intro I; apply packed_value; [lia|apply Forall_forall; intros x H; apply entry_fits, in_or_app; auto].
Qed.
Lemma packed_flags g (p : spine g) i : i < length p -> digit (flag_table p) (width p) i = flag_at p i.
Proof.
  intro I; apply packed_value; [lia|apply Forall_forall; intros x H; apply entry_fits, in_or_app; auto].
Qed.

Lemma digit_le_table T w i : digit T w i <= T.
Proof.
  destruct (proj2 (digit_relation_exact T w i _) eq_refl) as [q [r [z [H [R [Q _]]]]]].
  pose proof (power_positive (w*i)); nia.
Qed.

Lemma projected_edge g (p : spine g) T F w i e :
  term_value e T = grade_table p -> term_value e F = flag_table p ->
  term_value e w = width p -> term_value e i < length p -> holds e (edge T F w i).
Proof.
  intros HT HF HW I; set (j := term_value e i) in *.
  pose proof (packed_grades _ p j ltac:(lia)) as A.
  pose proof (packed_grades _ p (S j) ltac:(lia)) as B.
  pose proof (packed_flags _ p j I) as tag.
  pose proof (digit_le_table (grade_table p) (width p) j) as bound; rewrite A in bound.
  assert (within : grade_at p j <= term_value (extend (grade_at p j) e) (shift_term T)).
  { rewrite shift_term_value, HT; exact bound. }
  destruct (adjacent _ p j I) as [[copy same]|[app positive]]; [left|right];
    exists (grade_at p j); split; [exact within| |exact within|].
  all: unfold copy_fields, call_fields; cbn [holds]; rewrite !digit_value;
    cbn [term_value]; rewrite !shift_term_value; cbn [term_value extend];
    rewrite HT, HF, HW; fold j; intuition congruence.
Qed.

Theorem projected_history n (G : telescope n) s T g (D : judgment G s T g) :
  let p := project D in forall e,
    holds e (history (numeral (grade_table p)) (numeral (flag_table p))
                     (numeral (width p)) (numeral (length p))) /\
    digit (grade_table p) (width p) 0 = grade_at p 0 /\
    digit (grade_table p) (width p) (length p) = g.
Proof.
  intros p e; split.
  - unfold history, ArithmeticInductionSyntax.before, BAll; cbn [holds].
    intros i _ bound; unfold row; eapply (projected_edge _ p);
      rewrite ?shift_term_value, ?numeral_value; try reflexivity.
    cbn [term_value extend] in *; rewrite shift_term_value, numeral_value in bound; lia.
  - split; [apply packed_grades; lia|rewrite packed_grades, last_grade; lia].
Qed.

Print Assumptions projected_history.
