(** Inspect the genuine typing constructor at the root of the lambda body. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPricedDeletion Require Leaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rn := rename_term.
Inductive remaining := abstraction | application | conversion.
Definition tag k:=match k with abstraction=>CAbstraction|application=>CApplication|conversion=>CConversion end.
Theorem inspect G W R V H n D E c s T g Z
 (model0:derives G(TypingProgram.model V R(Succ W)H))(real:derives G(typed V H n D E c s T g))
 (simple:forall J f,moves G J f->forall k tail,derives J(Eq(rn f c)(unary(Leaves.tag k)tail))->derives J(rename_formula f Z))
 (rest:forall J f,moves G J f->forall k tail,derives J(Eq(rn f c)(unary(tag k)tail))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family model0 real).
 intros k valid;destruct k;cbn in valid;try solve[exfalso;intuition discriminate].
 all:intros J f a m fields rec orig;pose(key:=symmetry _ _ _ (fields 3)).
 - eapply(simple J f m Leaves.sort_leaf);exact key.
 - eapply(simple J f m Leaves.variable_leaf);exact key.
 - eapply(simple J f m Leaves.product_leaf);exact key.
 - eapply(rest J f m abstraction);exact key.
 - eapply(rest J f m application);exact key.
 - eapply(rest J f m conversion);exact key.
Qed.
Print Assumptions inspect.
