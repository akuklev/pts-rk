(** The right occurrence of the root comparison is the concrete height-four
    Bottom formation. Obtain its typing, tags, number and height in the
    very checker and graph installed by TraceEntry. *)
From Stdlib Require Import List.
From ManuscriptMeasuredBottom Require Canonical.
From ManuscriptBottomFormation Require Original Classifier.
From ManuscriptHeightEquality Require TraceEntry Resources Formation.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptGeneratedComparison Require SetupQuery Conversion.
From ManuscriptHeightComparison Require DepthQuery.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets TagInductionRules.
From ManuscriptProbeEntry Require ProbeRaw ProbeApplication.
From ManuscriptArithmeticTyping Require HeadFacts.
From ManuscriptPassSize Require PhaseDigit.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBoundedDigits ArithmeticTypedSourceTreeViews
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticBoundedDigitSubstitution ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation four := (numeral 4).
Local Abbreviation bottom := ArithmeticTypedSourceTreeViews.bottom_type.
Local Abbreviation empty := HeadFacts.empty.
Local Abbreviation U k := (unary TSort k).
Definition registers p T x l h z (i:nat) := nth i [p;Original.proof;nc 0;empty;bottom;T;U(nc 1);Zero;
 x;l;ProbeApplication.bottom;SubjectTags.zero_sort;z;h;four]Zero.
Theorem from_entry G e tags p T x l h Z
 (entry:derives G(TraceEntry.entry e))(tagger:derives G(SubjectTags.model(Storage.ceiling(e 0))tags))
 (source:derives G(fact(e 1)(Succ(e 0))Tree[p;tj(nc 0)empty bottom T]))
 (selected:derives G(SubjectTags.row(Storage.ceiling(e 0))tags p x l))
 (height:derives G(Depth.tree(e 18)(e 19)p h))(fits:derives G(Le h(e 8)))
 (use:forall J f z,mv G J f -> derives J(Le z(rn f(e 12))) ->
  derives J(DepthQuery.inputs(SetupQuery.query(act f e)(rn f tags))
    (registers(rn f p)(rn f T)(rn f x)(rn f l)(rn f h)z)
    (rn f(e 18))(rn f(e 19))(Add(rn f h)four)) -> derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose(C:=Canonical.from_entry _ _ _ entry tagger).
 pose(heights:=and_right _ _ _ C).
 pose(env:=and_left _ _ _(and_right _ _ _ entry)). pose(frame:=and_left _ _ _ entry).
 pose(limit:=ArithmeticAdditionOrder.monotone _ _ _ _ _ fits(and_right _ _ _ heights)).
 pose(extent:=PhaseDigit.comparison_fits _ _ _ _ _ _ _ _ _ _ _ _ _ (Add h four) frame limit).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ (Resources.tower _ _ env)extent).
 intros J f z m paid digit.
 pose proof(m _ entry)as updated;rewrite TraceEntry.entry_ren in updated.
 pose proof(m _ tagger)as t;rewrite TagInductionRules.model_ren in t.
 pose(state:=Canonical.from_entry J (act f e)(rn f tags)updated t).
 pose(form:=and_left _ _ _ state). pose(right:=and_left _ _ _(and_right _ _ _ state)).
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ updated))).
 pose(raw0:=ProbeRaw.construct J (rn f(e 0))(rn f(e 1))raw
   (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)(Canonical.width _ _ updated))).
 pose(R:=and_left _ _ _ form). pose(Y:=and_left _ _ _(and_right _ _ _(and_right _ _ _ form))).
 pose(N:=and_left _ _ _ raw0).
 pose proof(m _ height)as left;unfold Depth.tree in left;rewrite DepthView.row_ren in left.
 pose proof(m _ source)as L;rewrite fact_rename in L;cbn[map]in L;rewrite ArithmeticTypedSourceTreeViews.tj_rename in L.
 pose proof(m _ selected)as X;unfold SubjectTags.row in X;rewrite fact_rename in X;cbn[map rn]in X;rewrite ?TagPackets.ceiling_ren in X.
 change(derives J(ArithmeticBoundedDigits.digitF(rn f(e 14))(rn f(e 13))(rn f(Conversion.index e(Add h four)))z))in digit.
 rewrite Conversion.index_ren in digit.
 apply(use J f z m paid). unfold DepthQuery.inputs.
 exact(and_intro _ _ _ (eq_reflexivity _ _) (and_intro _ _ _ left (and_intro _ _ _ right
   (and_intro _ _ _ L (and_intro _ _ _ R (and_intro _ _ _ N (and_intro _ _ _ X (and_intro _ _ _ Y digit)))))))).
Qed.
Print Assumptions from_entry.
