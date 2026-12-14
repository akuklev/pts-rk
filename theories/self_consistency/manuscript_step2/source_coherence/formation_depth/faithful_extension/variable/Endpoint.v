(** Discharge the measured context lookup at the physical rule-3 occurrence. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticModelCarrier
 ArithmeticNaturalFunctionality ArithmeticCallArguments ArithmeticTermTowerBounds.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticDecoration Require TagInductionRules Storage SubjectTags TagPackets.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassSize Require RankWindow.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptSourceSix Require SignedGraft.
From ManuscriptSourceTyping Require Faithful VariableLift FormationSites PhysicalWrites.
From ManuscriptComparisonNodes Require TaggedNode.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptHeightEquality Require TraceEntry Formation Resources.
From ManuscriptFormationOffer Require Measured.
From ManuscriptFormedBinder Require FormationChoice.
From ManuscriptLookupCaller Require ContextChild Intake Writer Endpoint.
From ManuscriptFaithfulMeasured Require Contract.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation rr W R := (fact R (Succ W)).
Local Abbreviation k := RuleGraph.variable.
Local Abbreviation vk := SubjectTags.variable_case.
Local Abbreviation le G n m := (derives G (Le n m)).

(** Decode the physical index in its own checker. Only the Natural row
    needs promotion to compare its value with the canonical guard register. *)
Local Lemma physical_lookup G U R Q T a b
 (src : derives G (model U R (Succ U))) (upper : derives G (model Q T (Succ Q)))
 (inc : le G U Q) (old : derives G (rr U R Tree [ContextChild.node a b;RuleGraph.label k a]))
 (guard : derives G (FormationSites.premises Q T ArithmeticCheckerRules.rule_variable a)) :
 derives G (rr U R Lookup [a 1;a 5;a 6]).
Proof.
  pose (canonical := and_left _ _ _ (VariableLift.lookup_inputs G Q T a guard)).
  eapply (Intake.lookup _ _ _ _ _ _ src old). intros J f m i num hit.
  pose proof (m _ src) as src'. pose proof (m _ upper) as upper'.
  rewrite model_rename in src',upper'.
  pose proof (m _ canonical) as value. rewrite fact_rename in value.
  pose (lifted := ArithmeticModelCarrier.original_fact J _ _ _ _ _ _ (m _ inc) src' upper' num).
  pose (same := ArithmeticNaturalFunctionality.natural_unique J _ _ _ _ _ upper' lifted value).
  rewrite fact_rename. exact (ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _
    (eq_reflexivity _ _) same (eq_reflexivity _ _) hit).
Qed.

Theorem paired G e tags a b base W P S J V H L K D E Z
 (dst : derives G (model W P (Succ W))) (inc : le G (e 0) W)
 (tagger : derives G (SubjectTags.model (Storage.ceiling (e 0)) tags))
 (index_bank : derives G (TypingProgram.model S P (Succ W) J))
 (six : derives G (TypingProgram.model V P (Succ W) H)) (labels : derives G (CertificateLabels.model L K))
 (vfit : le G (PhysicalWrites.width base) V) (lfit : le G (PhysicalWrites.width base) L)
 (qfit : le G (e 0) base) (tfit : le G (Storage.ceiling (e 0)) base) (sfit : le G S base)
 (guard : derives G (FormationSites.premises (e 0) (e 1) ArithmeticCheckerRules.rule_variable a))
 (ctx : derives G (fact J (Succ S) Children [a 2;D;E]))
 (faithful : derives G (Contract.context e tags (e 20) (e 21) W P S J (a 0) (a 1) D E))
 (entry : derives G (TraceEntry.entry e))
 (old : derives G (rr (e 20) (e 21) Tree [ContextChild.node a b;RuleGraph.label k a]))
 (site : derives G (PhysicalOccurrence.occurs (e 20) (e 8) (ContextChild.node a b)))
 (use : forall I f, mv G I f -> forall v, derives I (ManuscriptFormationOffer.Measured.data (act f (Writer.input e tags a b)) v) ->
    derives I (Writer.linked (rn f (e 0)) (rn f tags) (act f a) (rn f b) (rn f V) (rn f H)
     (rn f L) (rn f K) (rn f D) (rn f E) (v 2) (v 4)) -> derives I (rename_formula f Z)) : derives G Z.
Proof.
  pose (frame := and_left _ _ _ entry).
  pose (src := and_left _ _ _ frame).
  pose (upper := and_left _ _ _ (and_right _ _ _ entry)).
  pose (raw0 := Resources.original _ _ upper).
  pose (mark := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry))).
  pose (grow := Formation.original_width _ (TraceEntry.initial e) (e 0) frame mark).
  pose (old_fit := Payment.within _ _ _ _ _ 0 old).
  pose (key := transitive _ _ _ _ old_fit grow).
  pose (root := and_left _ _ _ (and_right _ _ _ frame)).
  pose (within := PhysicalOccurrence.below_root G (e 20) (e 8) (ContextChild.node a b)
    (Payment.within _ _ _ _ _ 0 (and_left _ _ _ root)) old_fit site).
  pose (hit := physical_lookup G _ _ _ _ a b src raw0 grow old guard).
  pose (selected := ManuscriptLookupCaller.Endpoint.tagged G e tags a b entry tagger old site).
  eapply (ManuscriptFormationOffer.Measured.read G (Writer.input e tags a b) Z selected).
  intros I f m v result. apply (use I f m v result).
  pose proof (m _ faithful) as rel. rewrite Contract.context_ren in rel.
  pose proof (m _ hit) as physical. rewrite fact_rename in physical.
  pose (choice := FormationChoice.Select I (act f e) (rn f tags) (rn f (a 0))
    (rn f (a 1)) (rn f (a 6)) (v 2) (v 4) (v 1) (v 0) (v 3) (v 5)
    (and_left _ _ _ result) (and_left _ _ _ (and_right _ _ _ result))
    (transitive _ _ _ _ (and_right _ _ _ (and_right _ _ _ result)) (m _ within))).
  pose (lookup := Contract.read I (act f e) (rn f tags) (rn f (e 20)) (rn f (e 21))
    (rn f W) (rn f P) (rn f S) (rn f J) (rn f (a 0)) (rn f (a 1)) (rn f D) (rn f E)
    (rn f (a 5)) (rn f (a 6)) (v 2) (v 4) rel physical choice).
  pose proof (m _ raw0) as orig. pose proof (m _ dst) as receiving.
  rewrite model_rename in orig,receiving.
  pose proof (m _ tagger) as tags0. rewrite TagInductionRules.model_ren in tags0.
  pose proof (m _ index_bank) as idx. pose proof (m _ six) as typ.
  rewrite TypingViews.model_ren in idx,typ.
  pose proof (m _ labels) as lab. rewrite SignedGraft.labels_ren in lab.
  pose proof (m _ vfit) as vr. pose proof (m _ lfit) as lr.
  cbn [rename_formula] in vr,lr. unfold PhysicalWrites.width in vr,lr.
  rewrite ArithmeticTermTowerBounds.iterate_rename in vr,lr.
  pose proof (m _ tfit) as tr. cbn [rename_formula] in tr. rewrite TagPackets.ceiling_ren in tr.
  pose proof (m _ guard) as guards. rewrite TaggedNode.guards_ren in guards.
  pose proof (m _ ctx) as context_row. rewrite fact_rename in context_row.
  pose proof (m _ key) as top.
  change (derives I (Le (rn f (SubjectTags.node vk (FormationSites.variable_source a b))) (rn f (e 0)))) in top.
  rewrite TagInductionRules.node_ren in top.
  eapply (VariableLift.at_lookup I (act f a) (rn f b) (v 0) (v 1) (v 2) (v 3) (v 4)
    (rn f base) (rn f (e 0)) (rn f (e 1)) (rn f tags) (rn f W) (rn f P) (rn f S) (rn f J)
    (rn f V) (rn f H) (rn f L) (rn f K) (rn f D) (rn f E)).
  all: first [exact orig|exact receiving|exact (m _ inc)|exact tags0|exact top|exact idx|exact typ|exact lab|
    exact vr|exact lr|exact (m _ qfit)|exact tr|exact (m _ sfit)|exact guards|exact context_row|exact lookup|exact (and_left _ _ _ result)].
Qed.
Print Assumptions paired.
