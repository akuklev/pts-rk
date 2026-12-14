(** The second replay uses the output tagger of insertion as its source
    tagger. Both proof keys and both heights come from the first board. *)
From Stdlib Require Import List.
From ManuscriptTransportCut Require Raw.
From ManuscriptAnnotatedRetag Require Cut.
From ManuscriptMeasuredRebase Require Insertion Converted Splice Endpoint.
From ManuscriptMeasuredRoot Require Intake Start.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptFormationGraph Require CutState CutCredit.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptFullCutObserver Require Tables.
From ManuscriptFullCutRoot Require Answer.
From ManuscriptShiftSchema Require Schema.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation slots := ManuscriptMeasuredRebase.Endpoint.slots.

Definition board (e a : env) x t y u cu hu cap R H K tags offsets checker :=
 Cut.board (e 5) (e 6) cap cu hu (slots a x t y u) R H K (e 22) tags offsets checker.

Theorem from_lift G (e a : env) x t y u d h0 cap R H K tags offsets checker
 cu hu uf um old p h raised marks
 (b := slots a x t y u)
 (z := board e a x t y u cu hu cap R H K tags offsets checker)
 (site : Splice.site G (e 5) (e 6) (e 3) (e 4) b)
 (seed : derives G (CutState.stored e (Insertion.seed a) (Insertion.key a) (Succ(a 8))))
 (models : derives G (Three.models (Start.raw_width (e 5) cap)
                            (Start.depth_width (e 5) cap) (Board.U (e 5)) R H K))
 (room : le G (e 3) (Start.raw_width (e 5) cap))
 (paid : le G (ManuscriptMeasuredRebase.Endpoint.fee a d h0) cap)
 (observers : derives G (Tables.bank z))
 (lookup : derives G (row (e 5) (e 6) Tree[cu;Converted.operand a]))
 (lookup_height : derives G (Depth.tree (e 3) (e 4) cu hu))
 (lookup_bound : le G hu (Converted.height a d))
 (lookup_ready : derives G (TagPackets.ready_formula (e 5) (e 22) cu uf um))
 (stored : derives G (CutState.stored e (Insertion.label a y u) p h))
 (hfit : le G h (Insertion.ceiling a h0))
 (ready : derives G (TagPackets.ready_formula (e 5) (e 22) p raised marks))
 (edge : derives G (Schema.edge e (Succ Zero) (Succ Zero) old raised)) :
 derives G (And (Answer.result (Planning.board z) (Intake.result b)
                        (CutCredit.cut (Succ(a 8)) hu h) uf raised)
                (Schema.edge e (Succ Zero) (Succ Zero) old raised)).
Proof.
  pose (data := Raw.at_keys G e a x t y u cu hu p h site lookup lookup_height stored).
  pose (limit := Splice.mono _ _ _ _ _ _ _ (reflexive G (Succ(a 8))) lookup_bound hfit).
  pose (context := and_right _ _ _ seed).
  refine (and_intro _ _ _ _ edge).
  exact (Cut.at_seed data cap R H K (Insertion.key a) (Succ(a 8))
    (e 22) tags offsets checker uf um raised marks
    models room (transitive _ _ _ _ limit paid) observers
    (and_left _ _ _ lookup_ready) (and_left _ _ _ ready)
    (and_left _ _ _ context) (and_right _ _ _ context)).
Qed.

Print Assumptions from_lift.
