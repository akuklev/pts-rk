(** The separating product with its arithmetic tests written out. The only
    predicate parameter is the two-place tower graph. Its required rank is
    nine. The comparison and addition in the PTS code are the actual
    constants used by the functional interpretation. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRCheck.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFunctionalCases.
From Hw Require Syntax Theories SuperexponentialCut.
From Pi1Models Require Product.
From Pi1Reflection Require Motive.
Import DirectRKernel.Core DirectRStructural.Structural DirectRCodes.Codes.
Unset Implicit Arguments.

Definition tests {D P : Type} (leq:D->D->P) (sum:D->D->D) (tower:D->D->P)
  (implies:P->P->P) (denies:P->P) (d x y h:D) : P :=
  implies (leq h d) (implies (leq d (sum h x)) (denies (tower h y))).

Lemma arithmetic_layout : Product.motive =
 Hw.Syntax.All (Hw.Syntax.All
  (tests Hw.Theories.le Hw.Theories.add SuperexponentialCut.bounded_tower_formula
    Hw.Syntax.Imp Hw.Syntax.Not (Hw.Syntax.Var 3) (Hw.Syntax.Var 2)
    (Hw.Syntax.Var 1) (Hw.Syntax.Var 0))).
Proof. reflexivity. Qed.

Definition graph_type := Arrow Domain (Arrow Domain (𝓤 9)).
Definition inside_binder : Term nat 5 :=
  let d := @PTSrk.Syntax.var nat 5 (fsucc (fsucc (fsucc fzero))) in
  let x := @PTSrk.Syntax.var nat 5 (fsucc (fsucc fzero)) in
  let y := @PTSrk.Syntax.var nat 5 (fsucc fzero) in
  let tower := @PTSrk.Syntax.var nat 5 (fsucc (fsucc (fsucc (fsucc fzero)))) in
  tests LeAt (fun a b=>app(app(lift_closed Codes.addition)a)b)
    (fun h z=>app(app tower h)z) Arrow Neg d x y V0.

Definition make_binary : Term nat 0 :=
 lam graph_type (lam (lift_closed Domain) (lam (lift_closed Domain)
  (lam (lift_closed Domain) (Π (lift_closed Domain) inside_binder)))).
Lemma formed : Typed ε make_binary (Arrow graph_type (Arrow Domain Motive.binary)).
Proof. RkCheck.certify_with 4096. Qed.

Definition at_graph {n} (g d:Term nat n) := app(app(lift_closed make_binary)g)d.
Lemma binary_typed {n} (G:Ctx nat n) g d
 (graph:Typed G g(lift_closed graph_type))(parameter:Typed G d(lift_closed Domain)):
 Typed G (at_graph g d) (lift_closed Motive.binary).
Proof.
 pose proof (lift_closed_typed G _ _ formed) as form.
 unfold lift_closed in form; rewrite !rename_arrow in form.
 unfold at_graph. eapply arrow_application;[eapply arrow_application;[exact form|exact graph]|exact parameter].
Qed.

Theorem use_at_good {n} (G:Ctx nat n) g d x
 (graph:Typed G g(lift_closed graph_type))(parameter:Typed G d(lift_closed Domain))
 (number:Typed G x(lift_closed Domain))(good:NegativeLogic.inhabited G(GoodAt x)):
 NegativeLogic.inhabited G(FunctionalCases.induction_result
    (app(lift_closed Motive.abstraction)(at_graph g d))x).
Proof. apply Motive.use_at_good;auto using binary_typed. Qed.

Print Assumptions arithmetic_layout.
Print Assumptions formed.
Print Assumptions use_at_good.
