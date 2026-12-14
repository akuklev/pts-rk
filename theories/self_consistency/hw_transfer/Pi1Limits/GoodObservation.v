(** A guarded arithmetic observation at two arbitrary domain elements. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder
 DirectRFunctionalSyntax DirectRFunctionalCases DirectRFunctionalMultiplication
 DirectRFunctionalTranslation DirectRFunctionalFormulaLogic DirectRFunctionalTerms
 DirectRFunctionalEquality DirectRFunctionalDeduction DirectRFunctionalCountermodel.
Import ListNotations Codes Core Structural NegativeLogic FirstOrder.
Unset Implicit Arguments.

Definition bound {n} (x y:term n) := disjunction (equal y zero) (less_equal x (multiplication x y)).
Definition law : formula 0 := universal (universal (bound (variable (fsucc fzero)) (variable fzero))).

Lemma branches {n} (x y:term n) : FunctionalSyntax.derives
 [disjunction (equal y zero) (less_equal (successor zero) y);
  implication (less_equal (successor zero) y) (less_equal x (multiplication x y))] (bound x y).
Proof.
 unfold bound. eapply FunctionalSyntax.disjunction_elim with
 (A:=equal y zero) (B:=less_equal (successor zero) y).
 - apply FunctionalSyntax.hypothesis; cbn; auto.
 - apply FunctionalSyntax.disjunction_left, FunctionalSyntax.hypothesis; cbn; auto.
 - apply FunctionalSyntax.disjunction_right. eapply FunctionalSyntax.implication_elim with
   (A:=less_equal (successor zero) y); apply FunctionalSyntax.hypothesis; cbn; auto.
Qed.

Lemma split_at {n k} (G:Ctx nat n) (env:Fin k -> Term nat n) x y
 (typed:forall i, Typed G (env i) (lift_closed Codes.Domain))
 (good:forall i, inhabited G (Codes.GoodAt (env i))) :
 inhabited G (translate_formula (bound x y) env).
Proof.
 eapply (FunctionalDeduction.preservation _ _ (branches x y) _ G env typed good).
 intros B [<-|[<-|[]]].
 - apply (FunctionalCases.bounded_case G 0 (translate_term env y));
   [apply FunctionalTerms.term_typed|apply FunctionalTerms.term_admitted];assumption.
 - change (inhabited G (Arrow (translate_formula (less_equal (successor zero) y) env) (translate_formula (less_equal x (multiplication x y)) env))). apply arrow_intro.
   + exact (FunctionalFormulaLogic.formula_formed (less_equal (successor zero) y) _ G env typed).
   + rewrite FunctionalFormulaLogic.formula_shift.
     apply FunctionalMultiplication.multiplication_order_left.
     1,2: apply FunctionalTerms.term_typed, FunctionalFormulaLogic.environment_shift, typed.
     1,2: apply FunctionalTerms.term_observed;
       [apply FunctionalFormulaLogic.environment_shift, typed|apply FunctionalEquality.admitted_environment_shift, good].
     change (inhabited (G & translate_formula (less_equal (successor zero) y) env) (translate_formula (less_equal (successor zero) y) (fun i => shift (env i)))).
     rewrite <- FunctionalFormulaLogic.formula_shift. apply newest.
Qed.

Theorem realized : Realizes (sentence_translation law).
Proof.
 unfold sentence_translation, law. do 2 apply FunctionalFormulaLogic.universal_introduction.
 apply split_at.
 - do 2 (apply FunctionalFormulaLogic.environment_shift, FunctionalFormulaLogic.environment_extend).
   intro i;exact (match i with end).
 - do 2 apply FunctionalEquality.admitted_environment_extend. intro i; exact (match i with end).
Qed.

Theorem outside_R : ~FunctionalSyntax.derives [] law.
Proof.
 intro pr. pose proof (FunctionalCountermodel.soundness [] _ pr
 (fun i => match i with end) (fun _ h => False_rect _ h) None None) as bad.
 apply bad; [discriminate|exact (fun h => h)].
Qed.
Print Assumptions realized.
Print Assumptions outside_R.
