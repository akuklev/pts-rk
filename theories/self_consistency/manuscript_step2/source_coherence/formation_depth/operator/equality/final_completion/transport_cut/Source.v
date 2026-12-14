(** Select the converted variable on the same board as the actual raised body.
    The client can observe the two specific keys after this single selection. *)
From Stdlib Require Import List.
From ManuscriptTransportCut Require Raw.
From ManuscriptMeasuredRebase Require Public Insertion Converted Splice Endpoint.
From ManuscriptFundedBoard Require Board.
From ManuscriptAnnotatedRetag Require Lift.
From ManuscriptCutOffset Require Actions.
From ManuscriptFormationGraph Require CutState.
From ManuscriptChangedDomain Require Newest.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticTypedSourceTreeViews
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G (Le n m)).

Lemma label_ren f a y u :
 rn f (Insertion.label a y u) = Insertion.label (act f a) (rn f y) (rn f u).
Proof.
  unfold Insertion.label; rewrite ArithmeticTypedSourceTreeViews.tj_rename,
    !ArithmeticBinaryConstructors.binary_rename; reflexivity.
Qed.

Lemma operand_ren f a : rn f (Converted.operand a) = Converted.operand (act f a).
Proof.
  unfold Converted.operand; rewrite ArithmeticTypedSourceTreeViews.tj_rename,
    ArithmeticBinaryConstructors.binary_rename; reflexivity.
Qed.

Theorem from_raised G B R V H a d c h0 x t y u cap S T K v oldtag middle offsets p h Z
 (W := Workspace.price B)
 (e := Lift.board W R a cap S T K oldtag middle offsets)
 (D : Public.inputs G B R V H a d c h0 x t y u)
 (tables : derives G (Public.first B cap S T K))
 (bank : derives G (ArithmeticOffsetSubstitutionSetup.conditions (Actions.small e v)))
 (allow : le G (Converted.height a d) cap)
 (stored : derives G (CutState.stored e (Insertion.label a y u) p h))
 (use : forall J f, mv G J f -> forall cu hu,
   Raw.data J (act f e) (act f a) (rn f x) (rn f t) (rn f y) (rn f u)
     cu hu (rn f p) (rn f h) ->
   le J hu (rn f (Converted.height a d)) -> derives J (rename_formula f Z)) :
 derives G Z.
Proof.
  destruct D as [site src dim vs small signed body height xs ts sx st] eqn:contents.
  pose (phase := Insertion.prepare _ _ _ _ _ _ _ _ _ _ _ site src dim vs small tables bank).
  pose (ans := Converted.run _ _ _ _ _ _ _ _ _ _ _ _ site src small bank phase signed allow).
  eapply (CutState.take _ _ _ _ _ ans).
  intros J f cu hu m proof paid.
  assert (lifted : derives J (CutState.stored (act f e)
    (Insertion.label (act f a) (rn f y) (rn f u)) (rn f p) (rn f h))).
  { pose proof (m _ stored) as moved; rewrite CutState.stored_ren,label_ren in moved; exact moved. }
  pose proof (m _ tables) as first; rewrite Public.first_ren in first.
  pose (original := Public.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m D).
  pose (raw_site := Raw.from_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ original first).
  rewrite operand_ren in proof.
  pose (both := and_right _ _ _ proof).
  apply (use J f m cu hu); [|exact paid].
  refine (Raw.at_keys J (act f e) (act f a) (rn f x) (rn f t) (rn f y) (rn f u)
    cu hu (rn f p) (rn f h) _ (and_left _ _ _ both) (and_right _ _ _ both) lifted).
  change (Splice.site J (rn f (Public.Q B cap)) (rn f S) (rn f (Public.V' B cap)) (rn f T)
    (Endpoint.slots (act f a) (rn f x) (rn f t) (rn f y) (rn f u))).
  rewrite Public.q_ren; unfold Public.V'; rewrite Board.v_ren.
  unfold Workspace.price; rewrite ArithmeticTermTowerBounds.iterate_rename; exact raw_site.
Qed.

Print Assumptions from_raised.
