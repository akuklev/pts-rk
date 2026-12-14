(** The original variable occurrence pays for the chosen formation in the common tagger. *)
From Stdlib Require Import List.
From ManuscriptLookupInduction Require Walk Query.
From ManuscriptLookupCaller Require AtTrace ContextChild Intake Readback Writer.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOperator Require Reserve.
From ManuscriptHeightEquality Require TraceEntry Formation Resources.
From ManuscriptFormationOffer Require Measured Publish.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptSourceTyping Require FormationSites PhysicalWrites Faithful.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticModelCarrier.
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

Theorem variable G e a b (entry : derives G (TraceEntry.entry e))
 (old : derives G (rr (e 20) (e 21) Tree [ContextChild.node a b;RuleGraph.label k a]))
 (site : derives G (PhysicalOccurrence.occurs (e 20) (e 8) (ContextChild.node a b))) :
 derives G (Reserve.typed (e 0) (a 0) (a 1) (a 6) (ContextChild.node a b)).
Proof.
  pose (raw := and_left _ _ _ (and_left _ _ _ entry)).
  eapply (Intake.lookup _ _ _ a b _ raw old). intros J f m i num hit.
  pose proof (m _ entry) as moved. rewrite TraceEntry.entry_ren in moved.
  pose proof (m _ old) as row. rewrite fact_rename in row.
  pose proof (m _ site) as pos. rewrite PhysicalOccurrence.occurs_ren in pos.
  rewrite Reserve.moved.
  eapply (AtTrace.at_lookup J (act f e) Query.Origin.type_case (rn f (a 0)) (rn f (a 1))
     (ArithmeticTreeCodes.pair_term (unary TVar (rn f (a 4))) (rn f (a 6))) _ i _ moved).
  - cbn [map] in row. change (derives J (rr (rn f (e 20)) (rn f (e 21)) Tree
      [rn f (ContextChild.node a b);rn f (tj (a 0) (a 1) (unary TVar (a 4)) (a 6))])) in row.
    rewrite ArithmeticTypedSourceTreeViews.tj_rename, ArithmeticArgumentPruning.unary_rename in row. exact row.
  - exact pos.
  - exact hit.
Qed.

Theorem tagged G e tags a b (entry : derives G (TraceEntry.entry e))
 (tagger : derives G (SubjectTags.model (Storage.ceiling (e 0)) tags))
 (old : derives G (rr (e 20) (e 21) Tree [ContextChild.node a b;RuleGraph.label k a]))
 (site : derives G (PhysicalOccurrence.occurs (e 20) (e 8) (ContextChild.node a b))) :
 derives G (Measured.result (Trace.target e tags (a 0) (a 1) (a 6) (ContextChild.node a b))).
Proof.
  pose (src := and_left _ _ _ (and_right _ _ _ entry)).
  eapply (Publish.from_stage _ _ (e 0)).
  - exact (and_intro _ _ _ (Resources.original _ _ src) (and_intro _ _ _ tagger (Resources.depth _ _ src))).
  - apply reflexive.
  - eapply transitive; [apply (ArithmeticTermTowerBounds.increasing 256)|].
    do 7 eapply and_right; exact entry.
  - exact (variable _ _ _ _ entry old site).
Qed.
Local Abbreviation le G n m := (derives G (Le n m)).
Theorem paired G e tags a b base W P S J V H L K D E Z
 (dst : derives G (model W P (Succ W))) (inc : le G (e 0) W)
 (tagger : derives G (SubjectTags.model (Storage.ceiling (e 0)) tags))
 (index_bank : derives G (TypingProgram.model S P (Succ W) J))
 (six : derives G (TypingProgram.model V P (Succ W) H)) (labels : derives G (CertificateLabels.model L K))
 (vfit : le G (PhysicalWrites.width base) V) (lfit : le G (PhysicalWrites.width base) L)
 (qfit : le G (e 0) base) (tfit : le G (Storage.ceiling (e 0)) base) (sfit : le G S base)
 (guard : derives G (FormationSites.premises (e 0) (e 1) ArithmeticCheckerRules.rule_variable a))
 (ctx : derives G (fact J (Succ S) Children [a 2;D;E]))
 (faithful : derives G (Faithful.faithful (e 0) (e 1) tags W P S J (a 0) (a 1) D E))
 (entry : derives G (TraceEntry.entry e))
 (old : derives G (rr (e 20) (e 21) Tree [ContextChild.node a b;RuleGraph.label k a]))
 (site : derives G (PhysicalOccurrence.occurs (e 20) (e 8) (ContextChild.node a b)))
 (use : forall I f, mv G I f -> forall v, derives I (Measured.data (act f (Writer.input e tags a b)) v) ->
    derives I (Writer.linked (rn f (e 0)) (rn f tags) (act f a) (rn f b) (rn f V) (rn f H)
     (rn f L) (rn f K) (rn f D) (rn f E) (v 2) (v 4)) -> derives I (rename_formula f Z)) : derives G Z.
Proof.
  pose (frame := and_left _ _ _ entry).
  pose (upper := and_left _ _ _ (and_right _ _ _ entry)).
  pose (mark := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry))).
  pose (grow := Formation.original_width _ (TraceEntry.initial e) (e 0) frame mark).
  pose (bound := transitive _ _ _ _ (ManuscriptObservationCost.Payment.within _ _ _ _ _ 0 old) grow).
  exact (Writer.write G e tags a b base W P S J V H L K D E Z (Resources.original _ _ upper)
    dst inc tagger bound index_bank six labels vfit lfit qfit tfit sfit guard ctx faithful
    (tagged _ _ _ _ _ entry tagger old site) use).
Qed.
Print Assumptions variable.
Print Assumptions tagged.
Print Assumptions paired.
