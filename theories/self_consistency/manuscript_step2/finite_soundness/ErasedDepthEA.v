(** The operand-independent result-depth test for the two actual dependent
    applications, expressed and refuted in the project's EA deduction. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder.
From FiniteSoundness Require Import RankOneTests.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic.

(** The depth of the right branch of each simple arrow. Both tested types
    end in U0, whose proposed base depth h stays an arbitrary EA term. *)
Fixpoint right_depth {n} h (t : Term nat n) : term :=
  match t with Π _ B => Succ (right_depth h B) | _ => h end.

Definition agree h r := And (Eq r (right_depth h (classifier (Test at_first))))
                           (Eq r (right_depth h (classifier (Test at_second)))).

Definition reject G h r : derives G (Not (agree h r)).
Proof.
  apply imp_intro; set (ctx := agree h r :: G).
  pose proof (assumption ctx _ (or_introl eq_refl : In (agree h r) ctx)) as agreed.
  pose (d := Succ (Succ h)).
  change (derives ctx (And (Eq r d) (Eq r (Succ d)))) in agreed.
  pose proof (ArithmeticEquality.transitivity ctx d r (Succ d)
    (ArithmeticEquality.symmetry ctx r d (and_left _ _ _ agreed))
    (and_right _ _ _ agreed)) as equal_depths.
  exact (imp_elim _ _ _ (ArithmeticDiscreteOrder.successor_impossible ctx d)
    (ArithmeticOrderDeductions.left_equality _ _ _ _ equal_depths
      (ArithmeticOrderDeductions.reflexive ctx d))).
Defined.

(** For every candidate budget and base depth, every result slot up to
    that budget fails at least one of the two fixed typing constraints. *)
Definition depth_sentence := All (All
  (BAll (Var 1) (Not (agree (Var 1) (Var 0))))).
Definition depth_deduction : derives [] depth_sentence.
Proof. do 3 apply all_intro; apply imp_intro, reject. Defined.

Print Assumptions depth_deduction.
