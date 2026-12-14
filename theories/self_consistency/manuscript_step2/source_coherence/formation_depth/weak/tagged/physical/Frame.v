(** Compare independently chosen full annotations across an actual older
    lookup. The predecessor certificate and the receiving board are internal. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticDigitBounds ArithmeticTermTowerBounds.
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

Theorem from_frame G t tags q R H K a c idx X Y u out left i right j
 (world:Agreement.trace G t tags)
 (raw:derives G(model q R(Succ q)))(dim:derives G(Depth.model(Schedule.depth q)H))
 (tagger:derives G(Rows.tags q K))(site:Physical.frame G q R(Schedule.depth q)H a c)
 (tail:derives G(row q R Lookup[a 1;idx;X]))
 (found:derives G(row q R Lookup[ext(a 1)(a 4);Succ idx;Y]))
 (old:derives G(Invariant.packet q(a 0)(a 1)X u c))
 (left_choice:FormationChoice.selected G t tags(a 0)(a 1)X left i)
 (right_choice:FormationChoice.selected G t tags(a 3)(ext(a 1)(a 4))Y right j)
 (ticket:le G(it Price.levels q)out)(inside:le G out(t 0))(height:le G(Step.parent a c)(t 8)):
 derives G(Evidence.result(t 0)(t 1)left i right j).
Proof.
 pose(fee:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone Schedule.levels Price.levels ltac:(vm_compute;lia) G q)ticket).
 eapply(Visit.from_frame G q R H K a c idx X Y u out _ raw dim tagger site tail found fee old).
 intros J f m p h x l seen. rewrite Evidence.moved.
 pose(b:=Visit.layout(act f a)(rn f c)(rn f X)(rn f u)p h).
 pose(v:=Lookup.at_sort b(rn f X)(rn f u)).
 pose(F:=Step.move_frame _ _ _ _ _ _ _ _ m site).
 destruct seen as [prior num next shift port].
 pose(body:=and_left _ _ _ prior).
 pose(hc:=and_right _ _ _(and_right _ _ _ body)).
 pose(clock:=Step.height J(act f a)(rn f c)h b eq_refl eq_refl hc).
 pose(D:=Input.Source J(rn f q)(rn f R)(Schedule.depth(rn f q))(rn f H)v (Physical.extension F)(Physical.tree F)
   (Physical.height F)(and_left _ _ _ body)(and_left _ _ _(and_right _ _ _ body))).
 pose proof(m _ ticket)as paid;cbn [rename_formula]in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 pose(bill:=Price.at_source _ _ _ _ _ _ D paid).
 pose(parts:=Rooms.split _ _ _ _ _ bill).
 pose(w:=Grade.trace_move _ _ _ _ _ m world).
 pose(limits:=Rooms.from_cost _ _ _ _ _ _ (Agreement.entry _ _ _ w)(Rooms.lookup parts)(m _ inside)).
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ dim)as ht;rewrite Depth.model_ren in ht;unfold Schedule.depth,ManuscriptArithmeticPass.Workspace.price in ht;
 rewrite ArithmeticTermTowerBounds.iterate_rename in ht.
 pose proof(m _ height)as limit;cbn [rename_formula]in limit;rewrite Step.parent_ren in limit.
 pose proof(m _ tail)as prev;pose proof(m _ found)as lk;rewrite fact_rename in prev,lk;
 cbn [map rename_term]in prev,lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 eapply(Entrance.at_lookup J(rn f q)(rn f R)(Schedule.depth(rn f q))(rn f H)b(rn f idx)(rn f X)(rn f Y)(rn f u)_ D src ht prev lk).
 pose(a':=Entrance.layout v(rn f Y)).
 apply(Install.at_donor J(act f t)(rn f tags)(rn f q)(rn f R)(Schedule.depth(rn f q))(rn f H)a'(rn f u)
   (Step.parent(act f a)(rn f c))(rn f K)x l(rn f left)(rn f i)(rn f right)(rn f j) _).
 - constructor;[exact w|exact(Rooms.source_local _ _ _ _ _ _ _ _ limits src ht limit)| |exact num|exact next| | |].
   + exact(and_intro _ _ _ (and_intro _ _ _ (and_left _ _ _ body)(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ body))
         (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left J(Succ(b 8))h)clock)))(and_right _ _ _ prior)).
   + exact(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m left_choice).
   + pose proof(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m right_choice)as choice.
     rewrite ArithmeticBinaryConstructors.binary_rename in choice;exact choice.
   + exact(transitive _ _ _ _ (Rooms.shift parts)(m _ inside)).
 - reflexivity.
 - reflexivity.
 - exact(and_left _ _ _(Rooms.donor_widths J(rn f q)(Schedule.depth(rn f q)))).
 - exact(Rooms.new_raw limits).
 - exact(Rooms.new_depth limits).
 - exact clock.
Qed.
Print Assumptions from_frame.
