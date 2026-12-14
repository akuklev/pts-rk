(** Recover the full Shift and numerical grade from the two actual
    transformed lookup rows. The predecessor full is shared by both reads. *)
From Stdlib Require Import List.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptArithmeticTyping Require TypingProgram HeadFacts.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W P:=(fact P(Succ W)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation rn:=rename_term.
Theorem newest G W P V K D E A g Y h (raw:derives G(model W P(Succ W)))
 (six:derives G(TypingProgram.model V P(Succ W)K))
 (actual:derives G(Faithful.output W P V K(ext D A)(ext E g)Zero Y h)):
 derives G(And(row W P Shift[Zero;A;Y])(Eq g h)).
Proof.
 apply and_intro.
 - exact(VariableContext.head_type _ _ _ _ _ _ raw(and_left _ _ _ actual)).
 - exact(ArithmeticEquality.symmetry _ _ _ (VariableContext.head_grade _ _ _ _ _ _ _ _ six(and_right _ _ _ actual))).
Qed.
Theorem older G W P V K D E A g i Y h Z (raw:derives G(model W P(Succ W)))
 (six:derives G(TypingProgram.model V P(Succ W)K))
 (actual:derives G(Faithful.output W P V K(ext D A)(ext E g)(Succ i)Y h))
 (use:forall J f,mv G J f->forall X,derives J(Le X(rn f W))->
   derives J(Faithful.output(rn f W)(rn f P)(rn f V)(rn f K)(rn f D)(rn f E)(rn f i)X(rn f h))->
   derives J(row(rn f W)(rn f P)Shift[Zero;X;rn f Y])->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose(grade:=VariableContext.tail_grade _ _ _ _ _ _ _ _ _ six(and_right _ _ _ actual)).
 eapply(VariableContext.tail_type G W P D A i Y Z raw(and_left _ _ _ actual)).
 intros J f m X tail shifted;pose proof(m _ grade)as grad;unfold HeadFacts.lookup in grad;rewrite fact_rename in grad.
 exact(use J f m X(Workspace.field _ _ _ _ _ 2 tail)(and_intro _ _ _ tail grad)shifted).
Qed.
Print Assumptions newest.
Print Assumptions older.
