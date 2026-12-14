From Stdlib Require Import Lists.List.
From DirectWindow Require Import Window Replay Ground Ladder Rule Sequent Ports Observer.
From DirectDiagramTests Require GroundFragment.
From DirectDiagramGoals Require PrefixSlice Controls Screen AtFixedChecker.
From DirectWitness Require Observation.
From ManuscriptOuterWalk Require Schema.
From ManuscriptObservationCost Require BoundedWalk.
Import E ListNotations.
Theorem checked_parent e G k t p w :
 let rows := PrefixSlice.names G k t (BoundedWalk.prop(BoundedWalk.both 10 Schema.schema)e) in
 let l := ledger rows [([1;5],0);([2;4],1);([3],2)] in
 verify l Observation.Published.A p w (GroundFragment.levels l Observation.Published.A p w)=true /\
 Screen.residual rows [([1;5],0);([2;4],1);([3],2)]=[].
Proof. split;[apply Controls.published|apply Screen.eliminates]. Qed.
Print Assumptions checked_parent.
