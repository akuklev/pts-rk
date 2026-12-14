(** The external tuple begins with the score. All entries, including the
    ordinal payload at slot 9, may be arbitrary R terms of the same scope. *)
From Stdlib Require Import List.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Uniform Require Import Language.
From ModelPacking Require Registers.
From TableHierarchy Require Check Language Endpoint.
Import ListNotations FirstOrder FunctionalSyntax.

Theorem shifted {n} G (physical:nat->term n)
 (checked:derives G(fm physical (Registers.later Check.validator))) :
 derives G(fm physical (Registers.later (TableHierarchy.Language.sentence
   (Hw.Syntax.All(Hw.Syntax.All(Hw.Theories.hierarchy_formula
      (Hw.Syntax.Var 0)(Hw.Syntax.Var 1))))))).
Proof.
 rewrite (Registers.formula_at Check.validator n physical (fun i=>physical(S i)) (fun _=>eq_refl)) in checked.
 rewrite (Registers.formula_at _ n physical (fun i=>physical(S i)) (fun _=>eq_refl)).
 exact (Endpoint.from_checked _ _ checked).
Qed.

Corollary scope0 (physical:nat->term 0) : derives [] (implication
 (fm physical (Registers.later Check.validator))
 (fm physical (Registers.later (TableHierarchy.Language.sentence
   (Hw.Syntax.All(Hw.Syntax.All(Hw.Theories.hierarchy_formula
      (Hw.Syntax.Var 0)(Hw.Syntax.Var 1)))))))).
Proof. apply implication_intro,shifted,hypothesis;now left. Qed.
Print Assumptions shifted.
Print Assumptions scope0.
