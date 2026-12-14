(** Publish the selected formation on the prescribed tagger.  In a faithful
    transformed telescope, its full type and grade are the two lookup values. *)
From Stdlib Require Import List.
From ManuscriptLookupCaller Require ContextChild.
From ManuscriptFormationOffer Require Measured Publish.
From ManuscriptFormationOperator Require Reserve.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticUniversalBlocks
 ArithmeticGroundHornSyntax ArithmeticDomainSyntax ArithmeticSubstitutionComposition.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation rr W R := (fact R (Succ W)).

Theorem tagged G e tags a b (entry : derives G (TraceEntry.entry e))
 (tagger : derives G (SubjectTags.model (Storage.ceiling (e 0)) tags))
 (ctx : derives G (Reserve.typed (e 0) (a 0) (a 1) (a 6) b)) :
 derives G (Measured.result (Trace.target e tags (a 0) (a 1) (a 6) (ContextChild.node a b))).
Proof.
  pose (src := and_left _ _ _ (and_right _ _ _ entry)).
  eapply (Publish.from_stage _ _ (e 0)).
  - exact (and_intro _ _ _ (Resources.original _ _ src)
      (and_intro _ _ _ tagger (Resources.depth _ _ src))).
  - apply reflexive.
  - eapply transitive; [apply (ArithmeticTermTowerBounds.increasing 256)|].
    do 7 eapply and_right; exact entry.
  - exact (ContextChild.charge _ _ _ _ _ _ _ _ (reflexive _ _) (ContextChild.below G a b) ctx).
Qed.

Lemma faithful_ren Q R tags W P V K d C D E f :
 rename_formula f (Faithful.faithful Q R tags W P V K d C D E) =
 Faithful.faithful (rn f Q) (rn f R) (rn f tags) (rn f W) (rn f P) (rn f V) (rn f K)
  (rn f d) (rn f C) (rn f D) (rn f E).
Proof.
  rewrite <- ArithmeticDomainSyntax.variables_substitution.
  unfold Faithful.faithful, Faithful.cap.
  rewrite ArithmeticUniversalBlocks.block_subst, Faithful.branch_sub,
    !ArithmeticGroundHornSyntax.lifted_up.
  cbn [subst_term]. rewrite TagPackets.ceiling_sub, !ArithmeticSubstitutionComposition.term_variables.
  reflexivity.
Qed.

Theorem in_context G e W P V K D E i Z
 (map0 : derives G (Faithful.faithful (e 0) (e 1) (e 2) W P V K (e 5) (e 6) D E))
 (lookup : derives G (rr (e 0) (e 1) Lookup [e 6;i;e 7]))
 (chosen : derives G (Measured.result e))
 (use : forall J f, mv G J f -> forall a,
  derives J (Measured.data (act f e) a) ->
  derives J (Faithful.output (rn f W) (rn f P) (rn f V) (rn f K)
    (rn f D) (rn f E) (rn f i) (a 2) (a 4)) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
  eapply (Measured.read _ _ _ chosen). intros J f m a data.
  pose proof (m _ map0) as relation. rewrite faithful_ren in relation.
  pose proof (m _ lookup) as old. rewrite fact_rename in old.
  exact (use J f m a data (Faithful.read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    relation old (and_left _ _ _ data))).
Qed.
Print Assumptions tagged.
Print Assumptions in_context.
