(** Faithful lookup at an extension. The two selected formations may be
    independently constructed proofs in the common comparison trace. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticTermTowerBounds ArithmeticModelCarrier.
From ManuscriptFaithfulNewest Require Stage Install.
From ManuscriptShiftOlder Require Evidence.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptShiftChoice Require Grade.
From ManuscriptShiftComparison Require Independent.
From ManuscriptHeightEquality Require Resources.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Receiver.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptLookupFull Require Mark Rows.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptStandaloneWeak Require Lookup Input.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptFormationOperator Require Reserve.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row q R op xs:=(fact R(Succ q)op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).

Theorem at_shift G t tags q R H a c out p h X Y u left i right j
 (s:Stage.at_frame G t tags q R H a c out)
 (tree:derives G(row q R Tree[p;tj(a 0)(a 1)X(U u)]))
 (depth:derives G(Depth.tree(Schedule.depth q)H p h))(paid:le G h c)
 (shifted:derives G(row q R Shift[Zero;X;Y]))
 (before:FormationChoice.selected G t tags(a 0)(a 1)X left i)
 (after:FormationChoice.selected G t tags(a 3)(ext(a 1)(a 4))Y right j):
 derives G(Evidence.result(t 0)(t 1)left i right j).
Proof.
 eapply(Mark.choose G q R(Schedule.depth q)p(a 0)(a 1)X(U u) _ (Stage.raw s)(reflexive _ _)tree).
 intros J f m K x l _ _ _ tagger ready. rewrite Evidence.moved.
 pose proof(m _ tree)as tr;rewrite fact_rename in tr;cbn [map]in tr;
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in tr.
 pose proof(m _ depth)as ht;unfold Depth.tree in ht;rewrite DepthView.row_ren in ht;
 unfold Schedule.depth,Workspace.price in ht;rewrite ArithmeticTermTowerBounds.iterate_rename in ht.
 pose proof(m _ shifted)as sh;rewrite fact_rename in sh.
 pose proof(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m after)as choice;
 rewrite ArithmeticBinaryConstructors.binary_rename in choice.
 exact(Install.at_ready J(act f t)(rn f tags)(rn f q)(rn f R)(rn f H)(act f a)(rn f c)(rn f out)
  (rn f p)(rn f h)(rn f X)(rn f Y)(rn f u)K x l(rn f left)(rn f i)(rn f right)(rn f j)
  (Stage.move _ _ _ _ _ _ _ _ _ _ _ m s)tr ht(m _ paid)tagger ready sh
  (fun _ _=>Grade.selection_move _ _ _ _ _ _ _ _ _ _ m before)choice).
Qed.

Theorem newest G t tags q R H a c out Y left i right j
 (s:Stage.at_frame G t tags q R H a c out)
 (found:derives G(row q R Lookup[ext(a 1)(a 4);Zero;Y]))
 (before:FormationChoice.selected G t tags(a 0)(a 1)(a 4) left i)
 (after:FormationChoice.selected G t tags(a 3)(ext(a 1)(a 4))Y right j):
 derives G(Evidence.result(t 0)(t 1)left i right j).
Proof.
 pose(F:=Stage.physical s).
 exact(at_shift G t tags q R H a c out c c(a 4)Y(a 5)left i right j s(Physical.tree F)(Physical.height F)
  (reflexive _ _)(VariableContext.head_type _ _ _ _ _ _ (Stage.raw s)found)before after).
Qed.

Theorem older G t tags q R H a c out idx X Y left i right j
 (s:Stage.at_frame G t tags q R H a c out)
 (old:derives G(Reserve.typed q(a 0)(a 1)X c))
 (tail:derives G(row q R Lookup[a 1;idx;X]))
 (found:derives G(row q R Lookup[ext(a 1)(a 4);Succ idx;Y]))
 (before:FormationChoice.selected G t tags(a 0)(a 1)X left i)
 (after:FormationChoice.selected G t tags(a 3)(ext(a 1)(a 4))Y right j):
 derives G(Evidence.result(t 0)(t 1)left i right j).
Proof.
 pose(sh:=Lookup.tail_shift G q R(a 1)(a 4)idx X Y(Stage.raw s)tail found).
 eapply(Receiver.packet _ _ _ _ _ _ _ _ _ (Stage.raw s)(Stage.dim s)old).
 intros J f m u p h tree depth paid. rewrite Evidence.moved.
 pose proof(m _ sh)as shifted;rewrite fact_rename in shifted.
 pose proof(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m after)as choice;rewrite ArithmeticBinaryConstructors.binary_rename in choice.
 exact(at_shift J(act f t)(rn f tags)(rn f q)(rn f R)(rn f H)(act f a)(rn f c)(rn f out)
  p h(rn f X)(rn f Y)u(rn f left)(rn f i)(rn f right)(rn f j)
  (Stage.move _ _ _ _ _ _ _ _ _ _ _ m s)tree depth paid shifted
  (Grade.selection_move _ _ _ _ _ _ _ _ _ _ m before)choice).
Qed.

(** The caller can also name the tag on the literal declaration key. Its
    decoded grade is field 6 of the extension guard. *)
Theorem declaration G t tags q R H a c out Y K left marks right j
 (s:Stage.at_frame G t tags q R H a c out)
 (tagger:derives G(Rows.tags q K))(selected:derives G(TagPackets.ready_formula q K c left marks))
 (found:derives G(row q R Lookup[ext(a 1)(a 4);Zero;Y]))
 (after:FormationChoice.selected G t tags(a 3)(ext(a 1)(a 4))Y right j):
 derives G(Evidence.result(t 0)(t 1)left(a 6)right j).
Proof.
 pose(F:=Stage.physical s). pose(world:=Stage.trace s).
 eapply(Install.at_ready G t tags q R H a c out c c(a 4)Y(a 5)K left marks left(a 6)right j s
   (Physical.tree F)(Physical.height F)(reflexive _ _)tagger selected
   (VariableContext.head_type _ _ _ _ _ _ (Stage.raw s)found));[|exact after].
 intros loc recorded.
 pose(dst:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
 pose(rank:=Input.rank(Physical.newest _ _ _ _ _ _ _ F)).
 exact(Grade.promote _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ world (Stage.raw s)(Stage.dim s)
  (Independent.original_room loc)(Independent.measured_room loc)(Independent.height_room loc)
  (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (Independent.original_room loc)(Stage.raw s)dst rank)recorded).
Qed.
Print Assumptions at_shift.
Print Assumptions newest.
Print Assumptions older.
Print Assumptions declaration.
