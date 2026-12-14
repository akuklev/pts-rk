(** Read the fiber grade from the rule identifier and keep the valuation
    that supplies the guards and the two projected child typings. *)
From SubstitutionBinders Require Import Ops.
From CutTransform Require VarCut.
From LocalLookup Require BinderFields.
From PassProduct Require Open.
From PTSrk.SelfConsistency Require Import ArithmeticClauseArguments ArithmeticGroundHornSyntax
 ArithmeticCheckerRules ArithmeticClauseFormula ArithmeticHornProofs ArithmeticTypedSourceApplicationRules
 ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerRules.ArithmeticCheckerRules.
Local Abbreviation rn := rename_term.
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi := (binary TPi).
Local Abbreviation U := (unary TSort).
Definition key d D A B a k := pair_term (nc 4) (codes [d;D;A;B;a;k]).

Lemma fiber_field G d D A B a c d' D' A' B' a' k
 (h:derives G (Eq (key d D A B a c) (key d' D' A' B' a' k))):
 derives G (Eq c k).
Proof.
 unfold key in h.
 do 6 (let t := fresh in pose proof (ArithmeticPairDeductions.second _ _ _ _ _ h) as t;
       clear h; rename t into h).
 exact (ArithmeticPairDeductions.first _ _ _ _ _ h).
Qed.

Theorem open_rule G W R P d D A B T a0 k js Z
 (cl:derives G (ArithmeticGroundHornSyntax.clause_at rule_product W R (Succ W)
   (invoke Rule [key d D A B a0 k;tj d D (pi A B) T;codes js])))
 (kids:BinderFields.members G W P js)
 (use:forall J f n s a c av cv h hv, ext G J f ->
    Open.source J (rn f R) (rn f W) (rn f P) (rn f d) (rn f D) (rn f T)
      (rn f A) (rn f B) n s a c av cv h hv ->
    derives J (Eq c (rn f k)) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
 BinderFields.open_binder rule_product 12 G W R (key d D A B a0 k) d D (pi A B) T js.
 pose (rows := BinderFields.children _ _ _ _ _ labs (BinderFields.moved _ _ _ _ _ _ mv kids)).
 eapply (use _ _ (Var 2) (Var 3) (Var 6) (Var 7) (Var 8) (Var 9) (Var 11) (Var 10) mv).
 - constructor.
   + BinderFields.get_natural rule_product 0 dt.
   + BinderFields.get_natural rule_product 6 dt.
   + BinderFields.get_natural rule_product 4 dt.
   + BinderFields.get_natural rule_product 5 dt.
   + eapply (ArithmeticClauseArguments.premise _ rule_product R (Succ W) _ 7 Maximum
       [Succ (Var 8);Var 9;Var 10] ltac:(cbn;lia) eq_refl dt).
   + BinderFields.get_natural rule_product 8 dt.
   + eapply two_equal; [apply eq_reflexivity|exact eD|].
     exact (ArithmeticClauseArguments.premise _ rule_product R (Succ W) _ 1 Context
       [Var 2;Var 1] ltac:(cbn;lia) eq_refl dt).
   + eapply two_equal; [apply eq_reflexivity|exact ea|].
     exact (ArithmeticClauseArguments.premise _ rule_product R (Succ W) _ 2 Scope
       [Var 2;Var 4] ltac:(cbn;lia) eq_refl dt).
   + eapply two_equal; [apply eq_reflexivity|exact eb|].
     exact (ArithmeticClauseArguments.premise _ rule_product R (Succ W) _ 3 Scope
       [Succ (Var 2);Var 5] ltac:(cbn;lia) eq_refl dt).
   + exact et.
   + BinderFields.aligned rows 0.
   + BinderFields.aligned rows 1.
 - eapply fiber_field. exact (inv 0 eq_refl dt).
Qed.
Print Assumptions open_rule.
