(** Compare independently chosen full annotations across an actual older
    lookup. The predecessor certificate and the receiving board are internal. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticBoundedDigits ArithmeticTowerFixedIteration.
From SourceInduction Require SourceLengths.
From ManuscriptShiftPhysical Require Frame.
From ManuscriptShiftFunding Require Rooms Price.
From ManuscriptShiftOlder Require Visit Evidence Install.
From ManuscriptShiftPrepare Require Entrance.
From ManuscriptShiftChoice Require Grade.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Step.
From ManuscriptLookupFull Require Carry Invariant Rows.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptStandaloneWeak Require Lookup Input Site.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row q R op xs:=(fact R(Succ q)op xs).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.

Theorem from_digits G t tags q R H K a c idx X Y u out lo hi left i right j
 (world:Agreement.trace G t tags)
 (raw:derives G(model q R(Succ q)))(dim:derives G(Depth.model(Schedule.depth q)H))
 (tagger:derives G(Rows.tags q K))(site:Physical.frame G q R(Schedule.depth q)H a c)
 (tail:derives G(row q R Lookup[a 1;idx;X]))
 (found:derives G(row q R Lookup[ext(a 1)(a 4);Succ idx;Y]))
 (old:derives G(Invariant.packet q(a 0)(a 1)X u c))
 (left_choice:FormationChoice.selected G t tags(a 0)(a 1)X left i)
 (right_choice:FormationChoice.selected G t tags(a 3)(ext(a 1)(a 4))Y right j)
 (gap:le G(ArithmeticTowerFixedIteration.advance 4 lo)hi)(within:le G hi(t 10))
 (lower:derives G(ArithmeticBoundedDigits.digitF(t 14)(t 13)(SourceLengths.index 814(t 15)lo)q))
 (upper:derives G(ArithmeticBoundedDigits.digitF(t 14)(t 13)(SourceLengths.index 814(t 15)hi)out))
 (height:le G(Step.parent a c)(t 8)):
 derives G(Evidence.result(t 0)(t 1)left i right j).
Proof.
 pose(entry:=Agreement.entry _ _ _ world).
 pose(sg:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _ entry)))).
 pose(position:=SourceLengths.index_mono 814 G(t 15)hi(t 10)within).
 pose(fits:=transitive _ _ _ _ position(Rooms.stop_room G t entry)).
 exact(Frame.from_frame G t tags q R H K a c idx X Y u out left i right j
   world raw dim tagger site tail found old left_choice right_choice
   (Price.digits _ _ _ _ _ _ _ _ _ _ sg gap fits lower upper)
   (Rooms.digit_room _ _ _ _ entry position upper)height).
Qed.
Print Assumptions from_digits.
