(** Evaluate the bounded context query on the exact row of the old trace. *)
From Stdlib Require Import List.
From ManuscriptLookupInduction Require Walk Query.
From ManuscriptLookupCaller Require Funding ContextChild Intake Readback.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOperator Require Reserve.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptFormationOffer Require Measured Publish.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
From SourceInduction Require PacketSchedule.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceTreeViews
 ArithmeticTermTowerBounds ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation rr W R := (fact R (Succ W)).
Local Abbreviation k := RuleGraph.variable.

Theorem at_lookup G e kind d D v c ix X (entry : derives G (TraceEntry.entry e))
 (old : derives G (rr (e 20) (e 21) Tree [c;Query.Origin.form kind d D v]))
 (site : derives G (PhysicalOccurrence.occurs (e 20) (e 8) c))
 (index : derives G (rr (e 20) (e 21) Lookup [D;ix;X])) : derives G (Reserve.typed (e 0) d D X c).
Proof.
  eapply (Funding.from_occurrence _ _ _ _ _ entry old site).
  intros J f m bin len board. rewrite Reserve.moved.
  pose proof (m _ old) as row. rewrite fact_rename in row. cbn [map] in row.
  rewrite Query.Origin.form_rename in row.
  pose proof (m _ index) as found. rewrite fact_rename in found.
  exact (Walk.at_request J (Funding.schedule (act f e)) (rn f c) kind (rn f d) (rn f D)
    (rn f v) bin len _ _ (rn f ix) (rn f X) (Funding.original board) (Funding.segment board)
    row (Funding.request board) (Funding.within board) found).
Qed.
Print Assumptions at_lookup.
