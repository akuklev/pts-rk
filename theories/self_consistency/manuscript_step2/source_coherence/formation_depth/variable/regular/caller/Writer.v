(** Write the six-rule variable at the same classifier and grade selected
    by the measured original proof in the caller's tagger. *)
From Stdlib Require Import List.
From ManuscriptLookupCaller Require ContextChild Readback.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptFormationOffer Require Measured.
From ManuscriptSourceTyping Require Faithful VariableLift FormationSites PhysicalWrites.
From ManuscriptSourceSix Require SignedGraft.
From ManuscriptComparisonNodes Require TaggedNode.
From ManuscriptArithmeticDecoration Require TagInductionRules Storage SubjectTags TagPackets.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation vk := SubjectTags.variable_case.

Definition input e tags a b := Trace.target e tags (a 0) (a 1) (a 6) (ContextChild.node a b).
Definition linked Q tags a b V H L K D E T g := FormationSites.linked Q tags vk
 (FormationSites.variable_source a b) V H L K (a 2) D E (TypingProgram.node CVar [a 4]) T g.

Theorem write G e tags a b base W P S J V H L K D E Z
 (raw0 : derives G (raw (e 0) (e 1))) (dst : derives G (raw W P)) (inc : le G (e 0) W)
 (tagger : derives G (SubjectTags.model (Storage.ceiling (e 0)) tags))
 (key : le G (ContextChild.node a b) (e 0))
 (index_bank : derives G (TypingProgram.model S P (Succ W) J))
 (six : derives G (TypingProgram.model V P (Succ W) H)) (labels : derives G (CertificateLabels.model L K))
 (vfit : le G (PhysicalWrites.width base) V) (lfit : le G (PhysicalWrites.width base) L)
 (qfit : le G (e 0) base) (tfit : le G (Storage.ceiling (e 0)) base) (sfit : le G S base)
 (guard : derives G (FormationSites.premises (e 0) (e 1) ArithmeticCheckerRules.rule_variable a))
 (ctx : derives G (fact J (Succ S) Children [a 2;D;E]))
 (faithful : derives G (Faithful.faithful (e 0) (e 1) tags W P S J (a 0) (a 1) D E))
 (selected : derives G (Measured.result (input e tags a b)))
 (use : forall I f, mv G I f -> forall v, derives I (Measured.data (act f (input e tags a b)) v) ->
    derives I (linked (rn f (e 0)) (rn f tags) (act f a) (rn f b) (rn f V) (rn f H)
     (rn f L) (rn f K) (rn f D) (rn f E) (v 2) (v 4)) -> derives I (rename_formula f Z)) : derives G Z.
Proof.
  pose (rows := VariableLift.lookup_inputs G (e 0) (e 1) a guard).
  eapply (Readback.in_context G (input e tags a b) W P S J D E (a 5) Z faithful
    (and_right _ _ _ rows) selected).
  intros I f m v result lookup. apply (use I f m v result).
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
  pose proof (m _ guard) as old. rewrite TaggedNode.guards_ren in old.
  pose proof (m _ ctx) as context_row. rewrite fact_rename in context_row.
  pose proof (m _ key) as top.
  change (derives I (Le (rn f (SubjectTags.node vk (FormationSites.variable_source a b))) (rn f (e 0)))) in top.
  rewrite TagInductionRules.node_ren in top.
  eapply (VariableLift.at_lookup I (act f a) (rn f b) (v 0) (v 1) (v 2) (v 3) (v 4)
    (rn f base) (rn f (e 0)) (rn f (e 1)) (rn f tags) (rn f W) (rn f P) (rn f S) (rn f J)
    (rn f V) (rn f H) (rn f L) (rn f K) (rn f D) (rn f E)).
  all: first [exact orig|exact receiving|exact (m _ inc)|exact tags0|exact top|exact idx|exact typ|exact lab|
    exact vr|exact lr|exact (m _ qfit)|exact tr|exact (m _ sfit)|exact old|exact context_row|exact lookup|exact (and_left _ _ _ result)].
Qed.
Print Assumptions write.
