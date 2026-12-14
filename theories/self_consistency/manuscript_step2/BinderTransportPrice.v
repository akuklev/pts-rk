(** The exact serialization ceiling of the changed-binder certificate
    transformer costs a fixed number of rows for arbitrary coded inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic ElementaryArithmeticSyntax
  ArithmeticTermTowerBounds ArithmeticOrderDeductions.
From BinderTransport Require Checked.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation tower := ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.iterate.
Local Abbreviation height := ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.height.

Lemma ceiling_height : height (Checked.limit (Var 0) (Var 1) (Var 2)) = 36.
Proof. reflexivity. Qed.

Theorem ceiling G r e p q :
  derives G (Le r q) -> derives G (Le e q) -> derives G (Le p q) ->
  derives G (Le (Checked.limit r e p) (tower 36 q)).
Proof.
  intros Hr He Hp.
  set (args := fun i : nat => match i with 0 => r | 1 => e | _ => p end).
  change (derives G (Le (subst_term args (Checked.limit (Var 0) (Var 1) (Var 2)))
                        (tower (height (Checked.limit (Var 0) (Var 1) (Var 2))) q))).
  apply ArithmeticTermTowerBounds.expression_bound.
  intros [|[|i]]; assumption.
Defined.

Theorem closed_ceiling : derives []
  (All (All (All (All
    (Imp (Le (Var 3) (Var 0)) (Imp (Le (Var 2) (Var 0))
      (Imp (Le (Var 1) (Var 0))
        (Le (Checked.limit (Var 3) (Var 2) (Var 1)) (tower 36 (Var 0)))))))))).
Proof.
  do 4 apply all_intro. do 3 apply imp_intro.
  apply ceiling; apply assumption; cbn; auto.
Defined.

Print Assumptions closed_ceiling.
