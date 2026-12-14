(** Use a size bound on a generated certificate when no separate height
    calculation is needed. The source trace already supplies the height table. *)
From Stdlib Require Import List.
From ManuscriptChosenClassifier Require Bottom Choice.
From ManuscriptSourceDescendants Require SizeHeight.
From ManuscriptFormationBounds Require HeightCredit.
From ManuscriptFormationJoin Require TraceEndpoint.
From ManuscriptMeasuredBottom Require Tagged.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptFormationHeight Require Depth.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticTyping Require HeadFacts.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticCheckerFacts.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation empty := HeadFacts.empty.
Local Abbreviation bottom := ArithmeticTypedSourceTreeViews.bottom_type.

Theorem measured G e p j h (entry : derives G (TraceEntry.entry e)) (cap : derives G (Le h (e 8)))
 (src : derives G (fact (e 1) (Succ (e 0)) Tree [p;j])) (bound : derives G (HeightCredit.fits h p)) :
 derives G (Depth.tree (e 18) (e 19) p h).
Proof.
 pose (env := and_left _ _ _ (and_right _ _ _ entry)).
 pose (tail := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ entry))).
 pose (point := and_left _ _ _ tail).
 pose (fee := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ tail)))).
 exact (SizeHeight.from_code G (e 0) (e 1) (e 18) (e 19) p j h (Resources.original _ _ env)
  (Resources.depth _ _ env) fee src (transitive _ _ _ _ cap (Payment.within _ _ _ _ _ 0 (and_left _ _ _ point))) bound).
Qed.
Theorem closed_source G e tags z H K p a A b g cert s l
 (entry : derives G (TraceEntry.entry e)) (space : derives G (TraceEntry.comparison_room e))
 (selected : derives G (Tagged.pair e tags)) (size : derives G (HeightCredit.fits (e 8) p))
 (formed : derives G (Faithful.formed (e 0) (e 1) tags (nc 0) empty bottom a p A b g))
 (subject : derives G (TagPackets.ready_formula (e 0) tags (e 8) s l))
 (written : derives G (CertificateLabels.paired z K z H Zero empty empty cert s l A g)) :
 derives G (TraceEndpoint.evidence e tags z H K).
Proof.
 eapply (Bottom.from_formation _ _ _ _ _ _ p (e 8) _ _ _ _ cert s l entry space selected
   (measured _ _ _ _ _ entry (reflexive _ _) (and_left _ _ _ formed) size) (reflexive _ _) formed subject written).
Qed.
Print Assumptions measured.
Print Assumptions closed_source.
