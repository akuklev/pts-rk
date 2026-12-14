(** Original equality conversion changes the classifier shared by the two
    endpoints. Independent typings of each endpoint determine the very same
    annotated term, so both concrete erasures and the signed key survive. *)
From Stdlib Require Import List.
From ManuscriptFinalConv Require Evidence.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptHeightEquality Require Formation Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax
 ArithmeticClauseInvariant ArithmeticCallArguments ArithmeticCallSyntax ArithmeticModelCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.

Lemma keep G V H z n A B A' B' x y ep
 (left : derives G (Eq A A')) (right : derives G (Eq B B'))
 (old : derives G (Evidence.rows V H z n A B x y ep)) :
 derives G (Evidence.rows V H z n A' B' x y ep).
Proof.
 pose (one:=and_left _ _ _ old). pose (tail:=and_right _ _ _ old).
 apply and_intro.
 - eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact left|apply eq_reflexivity|exact one].
 - apply and_intro;[|exact (and_right _ _ _ tail)].
   eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact right|apply eq_reflexivity|exact (and_left _ _ _ tail)].
Qed.

Theorem packet G e tags d C s t n A B A' B' V H z
 (world : Agreement.trace G e tags)
 (depth : derives G (fact (e 1) (Succ(e 0)) Natural[d;n]))
 (old_left : Agreement.occurrence G e tags d C s A)
 (old_right : Agreement.occurrence G e tags d C t B)
 (new_left : Agreement.occurrence G e tags d C s A')
 (new_right : Agreement.occurrence G e tags d C t B')
 (child : derives G (Evidence.packet V H z n A B)) :
 derives G (Evidence.packet V H z n A' B').
Proof.
 pose (left:=Agreement.wires G e tags d C s A A' n world depth old_left new_left).
 pose (right:=Agreement.wires G e tags d C t B B' n world depth old_right new_right).
 eapply (Evidence.read _ _ _ _ _ _ _ _ child).
 intros J f m x y ep rows. rewrite Evidence.moved.
 pose (next:=keep _ _ _ _ _ _ _ _ _ _ _ _ (m _ left) (m _ right) rows).
 exact (Evidence.put _ _ _ _ _ _ _ x y ep (and_left _ _ _ next)
   (and_left _ _ _ (and_right _ _ _ next))
   (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ next)))
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ next)))).
Qed.

Theorem rule15 G e tags a A B A' B' V H z
 (world : Agreement.trace G e tags)
 (guard : derives G (RuleGraph.guard (e 20)(e 21) RuleGraph.conversion_eq a))
 (old_left : Agreement.occurrence G e tags (a 0)(a 1)(a 4) A)
 (old_right : Agreement.occurrence G e tags (a 0)(a 1)(a 5) B)
 (new_left : Agreement.occurrence G e tags (a 0)(a 1)(a 4) A')
 (new_right : Agreement.occurrence G e tags (a 0)(a 1)(a 5) B')
 (child : derives G (Evidence.packet V H z (a 2) A B)) :
 derives G (Evidence.packet V H z (a 2) A' B').
Proof.
 pose(entry:=Agreement.entry _ _ _ world). pose(frame:=and_left _ _ _ entry).
 pose(resources:=and_left _ _ _(and_right _ _ _ entry)).
 pose(width:=Formation.original_width _ _ _ frame(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
 assert (num : derives G (fact(e 21)(Succ(e 20))Natural[a 0;a 2])).
 { unfold RuleGraph.guard in guard.
   cbn[RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_equality_conversion
       make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in guard.
   rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in guard.
   exact (and_left _ _ _ guard). }
 pose(depth:=ArithmeticModelCarrier.original_fact G(e 20)(e 0)(e 21)(e 1)Natural[a 0;a 2]
   width(and_left _ _ _ frame)(Resources.original _ _ resources) num).
 exact (packet G e tags (a 0)(a 1)(a 4)(a 5)(a 2) A B A' B' V H z
          world depth old_left old_right new_left new_right child).
Qed.
Print Assumptions keep.
Print Assumptions rule15.
