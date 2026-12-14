(** Independently measured endpoints of a variable or a sort have the
    same full wire across a change of declaration, including conversions. *)
From Stdlib Require Import List.
From ManuscriptSourceSix Require VariableSelection TaggerFunction.
From ManuscriptArithmeticElaboration Require SortOccurrence.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticEquality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.

Definition term_at (variable:bool) i:=unary(if variable then TVar else TSort)i.

Lemma literal variable G e tags d C i full (world:Agreement.trace G e tags)
 (seen:Agreement.occurrence G e tags d C(term_at variable i)full):
 derives G(Eq full(term_at variable i)).
Proof.
 destruct seen as [p T l h tree tagged _ _].
 destruct world as [entry _ tagger].
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry))).
 destruct variable.
 - pose(known:=VariableSelection.from_tree _ _ _ _ _ _ _ _ _ raw tagger tree).
   exact(and_left _ _ _(TaggerFunction.unique _ _ _ _ _ _ _ _ tagger tagged(and_left _ _ _ known))).
 - pose(known:=SortOccurrence.from_tree _ _ _ _ _ _ _ _ _ raw tagger tree).
   exact(and_left _ _ _(TaggerFunction.unique _ _ _ _ _ _ _ _ tagger tagged(and_left _ _ _(and_left _ _ _ known)))).
Qed.

Theorem across variable G e tags e' tags' d C d' C' i x y
 (source:Agreement.trace G e tags)(target:Agreement.trace G e' tags')
 (old:Agreement.occurrence G e tags d C(term_at variable i)x)
 (new:Agreement.occurrence G e' tags' d' C'(term_at variable i)y):derives G(Eq x y).
Proof.
 exact(transitivity _ _ _ _ (literal _ _ _ _ _ _ _ _ source old)
   (symmetry _ _ _ (literal _ _ _ _ _ _ _ _ target new))).
Qed.
Print Assumptions across.
