From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language Selector.
From UniformLogic Require Branch.
From ModelChoice Require Virtual Choice Selected Readback BoundaryBridge.
Import ListNotations FirstOrder FunctionalSyntax.

Lemma same_selected_data {n} G P k (g u : term n) xs zs
 (st : derives G (Virtual.stop (Choice.law P (S k)) g))
 (su : derives G (Virtual.stop (Choice.law P (S k)) u))
 (left : Readback.report G P k g xs) (right : Readback.report G P k u zs) :
 derives G (equal g u) /\
 (forall j, derives G (equal (nth j xs zero) (nth j zs zero))) /\
 (forall i data, length data = k ->
   derives G (fm (names (Selected.ground_env (i :: data))) P) ->
   derives G (less_equal (numeral i) (nth 0 xs zero))).
Proof.
 split; [exact (Virtual.unique _ G g u st su) | split].
 - exact (Readback.independent G P k g u xs zs st su left right).
 - exact (Readback.threshold _ _ _ _ _ left).
Qed.

Lemma reason_for_stopping {n} G condition (g : term n) :
 derives G (iff (Virtual.stop condition g)
   (conjunction (Virtual.good condition g)
      (disjunction (Selector.boundary g) (neg (Virtual.test condition (successor g)))))).
Proof. exact (BoundaryBridge.exact_stop condition G g). Qed.

Print Assumptions same_selected_data.
Print Assumptions reason_for_stopping.
