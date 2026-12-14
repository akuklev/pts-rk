(** Select the formation of the classifier of the actual original root.
    Compare that very formation to canonical Bottom before writing the pair. *)
From Stdlib Require Import List.
From ManuscriptWholeStart Require Formation.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptWholeRoot Require Readback.
From ManuscriptMeasuredBottom Require Canonical Tagged.
From ManuscriptBottomFormation Require Original.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptFormationOffer Require Measured.
From ManuscriptHeightEquality Require Resources TraceEntry.
From ManuscriptArithmeticTyping Require HeadFacts.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptProbeEntry Require ProbeRaw ProbeApplication.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDomainSyntax ArithmeticTypedSourceTreeViews.
Import ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Definition agrees(v:env):=And(Eq(v 2)ProbeApplication.bottom)(And(Eq(v 0)(nc 1))(Eq(v 4)(Succ Zero))).
Lemma identify G e tags v (entry:derives G(TraceEntry.entry e))(space:derives G(TraceEntry.comparison_room e))
 (fixed:derives G(Tagged.pair e tags))(selected:derives G(Measured.data(Readback.target e tags)v)):
 derives G(agrees v).
Proof.
 pose(canonical:=and_right _ _ _(and_right _ _ _ fixed)).
 pose(cmp:=and_right _ _ _ canonical).
 pose(raw:=Resources.original G e(and_left _ _ _(and_right _ _ _ entry))).
 pose(dn:=and_left _ _ _(ProbeRaw.construct G(e 0)(e 1)raw
   (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)(Canonical.width _ _ entry)))).
 exact(Choice.agreement G e tags(v 5)(numeral 4)(nc 0) HeadFacts.empty ArithmeticTypedSourceTreeViews.bottom_type
  (v 0)(nc 1)(v 1) Original.proof(v 2)(v 3)ProbeApplication.bottom SubjectTags.zero_sort(v 4)(Succ Zero)Zero
  entry space(and_left _ _ _ fixed)(and_right _ _ _(and_right _ _ _ selected))(and_right _ _ _ cmp)
  (and_left _ _ _(and_right _ _ _ selected))(and_left _ _ _ cmp)dn(and_left _ _ _ selected)(and_left _ _ _ canonical)).
Qed.
Theorem at_entry G e Z (entry:derives G(TraceEntry.entry e))(space:derives G(TraceEntry.comparison_room e))
 (use:forall J f,mv G J f->forall tags v, derives J(Tagged.pair(act f e)tags)->
   derives J(Measured.data(Readback.target(act f e)tags)v)->derives J(agrees v)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(Tagged.from_entry G e Z entry);intros J f tags m fee fixed.
 pose proof(m _ entry)as src;rewrite TraceEntry.entry_ren in src.
 eapply(ManuscriptFormationOffer.Measured.read _ _ _ (Formation.bottom J(act f e)tags src fixed));intros I g u v got.
 pose(steps:=fun A (old:derives G A)=>u _ (m _ old)).
 assert(both:mv G I(fun i=>g(f i)))by(intros A old;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(steps A old)).
 pose proof(both _ entry)as ent;rewrite TraceEntry.entry_ren in ent.
 pose proof(both _ space)as bill;rewrite TraceEntry.comparison_room_ren in bill.
 pose proof(u _ src)as next;rewrite TraceEntry.entry_ren in next.
 pose(tag:=Readback.move_pair _ _ _ _ _ u next fixed).
 assert(fixed2:derives I(Tagged.pair(act (fun i=>g(f i)) e)(rename_term g tags))).
 { unfold Tagged.pair,act in tag|-*;rewrite !ArithmeticEquality.rename_term_comp in tag;exact tag. }
 assert(formed:derives I(Measured.data(Readback.target(act(fun i=>g(f i))e)(rename_term g tags))v)).
 { change(derives I(Measured.data(Readback.target(act g(act f e))(rename_term g tags))v))in got.
   unfold Measured.data,Readback.target,Trace.target,act in got|-*;cbn [nth]in got|-*;
   rewrite !ArithmeticEquality.rename_term_comp in got;exact got. }
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 exact(use I _ both(rename_term g tags)v fixed2 formed(identify _ _ _ _ ent bill fixed2 formed)).
Qed.
Print Assumptions at_entry.
