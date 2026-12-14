(** Install the comparison entry in the tables returned by Formation.receive.
    The original model and all ten source and tower registers remain visible. *)
From Stdlib Require Import List Lia.
From ManuscriptFaithfulArbitrary Require Position Matrix.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptHeightEquality Require TraceEntry Formation Resources.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptUntaggedEquality Require SourceSeed SourceBase StagePrices PriorOccurrence.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptRoundPropagation Require Supply.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticAdditionCancellation
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticTermTowerBounds
 ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticFiniteSetActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation cap W:=(ArithmeticFiniteSetActions.capacity(Succ W)).
Definition kept (t e:env) := t 20=e 0 /\ t 21=e 1 /\ forall i,7<=i->i<=16->t i=e i.

Local Lemma storage G W q (within : derives G (Le W (Workspace.price q))) :
 derives G (Le (cap W) (SourceBase.raw q)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (cap (Var 0)) G (fun _ => W)
   (Workspace.price q) (fun _ => within)) as cost.
 eapply transitive; [exact cost|]. apply StagePrices.advance; vm_compute; lia.
Qed.

Local Lemma install G e q R H Z (F:derives G(PriorOccurrence.frame e))
 (paid:derives G(digit(e 14)(e 13)(Formation.stop e)q))(rows:derives G(Formation.rows e q R H))
 (use:forall J f,mv G J f->forall t,kept t(act f e)->derives J(TraceEntry.comparison_room t)->
   derives J(TraceEntry.entry t)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose (root := and_left _ _ _ (and_right _ _ _ F)).
 pose (binary := ArithmeticModelCarrier.original_fact G (e 0) q (e 1) R Binary
    [e 8;e 7;e 10] (Formation.original_width _ _ _ F paid) (and_left _ _ _ F)
    (and_left _ _ _ rows) (and_left _ _ _ root)).
 pose (b := and_right _ _ _ (and_right _ _ _ rows)).
 pose (rc := transitive _ _ _ _ (and_left _ _ _ b)
   (storage G q q (ArithmeticTermTowerBounds.increasing 256 G q))).
 pose (b' := and_right _ _ _ b).
 pose (hc := transitive _ _ _ _ (and_left _ _ _ b') (storage G _ q (reflexive _ _))).
 pose (checked := and_right _ _ _ b').
 pose proof (and_intro _ _ _ binary (and_left _ _ _ checked)) as point.
 eapply (Formation.prepare G e q R H _ F paid rows); intros J f Tag S K z m ready.
 pose (a := SourceSeed.params (act f (Formation.checker e q R H)) Tag S K z).
 apply (use J f m a).
 { split; [reflexivity|]. split;[reflexivity|]. intros i lo hi; do 17 (destruct i as [|i]; [first [reflexivity|lia]|]);lia. }
 { apply and_intro; [apply ArithmeticTermTowerBounds.height_monotone; lia|apply reflexive]. }
 pose proof (m _ F) as frame; rewrite PriorOccurrence.frame_ren in frame.
 pose proof (m _ paid) as mark; rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,Formation.stop_ren in mark.
 change (derives G (ArithmeticTypedSourceTreeViews.root_point q R (e 7) (e 8) (e 9) (e 10))) in point.
 pose proof (m _ point) as copy; rewrite ArithmeticTypedSourceTreeViews.root_point_rename in copy.
 pose proof (m _ (and_right _ _ _ checked)) as depth; unfold Depth.tree in depth; rewrite DepthView.row_ren in depth.
 pose (fixed := Resources.fixed _ a ready).
 pose (room := and_right _ _ _ (and_right _ _ _ fixed)).
 pose (width := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ room))).
 pose proof (m _ rc) as raw_code; cbn [rename_formula] in raw_code; unfold SourceBase.raw in raw_code; rewrite ArithmeticTermTowerBounds.iterate_rename in raw_code.
 pose proof (m _ hc) as depth_code; cbn [rename_formula] in depth_code; unfold SourceBase.raw in depth_code; rewrite ArithmeticTermTowerBounds.iterate_rename in depth_code.
 unfold TraceEntry.entry; apply and_intro; [exact frame|]. apply and_intro; [exact ready|].
 apply and_intro; [exact mark|]. apply and_intro; [exact copy|]. apply and_intro; [exact depth|].
 apply and_intro; [exact (transitive _ _ _ _ raw_code width)|].
 apply and_intro; [exact (transitive _ _ _ _ depth_code width)|].
 change (derives J (Le (Workspace.price (rn f q)) (rn f (Workspace.price q)))).
 unfold Workspace.price; rewrite ArithmeticTermTowerBounds.iterate_rename; apply reflexive.
Qed.

Theorem from_frame G e Z (frame:derives G(PriorOccurrence.frame e))
 (quarters:derives G(Matrix.quarters e))
 (use:forall J f,mv G J f->forall t,kept t(act f e)->derives J(Position.halves t)->
   derives J(TraceEntry.comparison_room t)->derives J(TraceEntry.entry t)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(seg:=and_left _ _ _(and_right _ _ _(and_right _ _ _ frame))).
 assert(fit:derives G(Le(Formation.stop e)(e 11)))by
 (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(PriorOccurrence.inside _ _ Zero frame(zero _ _))]).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ seg fit);intros J f q m _ mark;rewrite Formation.stop_ren in mark.
 pose proof(m _ frame)as F;rewrite PriorOccurrence.frame_ren in F.
 eapply(Formation.receive _ _ _ _ F mark);intros I g R H u built.
 pose proof(u _ F)as F1;rewrite PriorOccurrence.frame_ren in F1.
 pose proof(u _ mark)as paid;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,Formation.stop_ren in paid.
 eapply(install _ _ _ _ _ _ F1 paid built);intros L j n t [w [s same]] room entry.
 pose(v:=Supply.join _ _ _ _ _(Supply.join _ _ _ _ _ m u)n).
 rewrite !ArithmeticDomainSyntax.rename_formula_comp;apply(use L _ v t);[| |exact room|exact entry].
 - split;[unfold act in w;rewrite !rename_term_comp in w;exact w|].
   split;[unfold act in s;rewrite !rename_term_comp in s;exact s|].
   intros i lo hi;pose proof(same i lo hi)as h;unfold act in h;rewrite !rename_term_comp in h;exact h.
 - unfold Position.halves;rewrite w,(same 11 ltac:(lia) ltac:(lia)),(same 15 ltac:(lia) ltac:(lia)).
   exact(n _ (u _ (m _ quarters))).
Qed.
Print Assumptions from_frame.
