(** The physical extension chooses its entering declaration and installs the
    measured context on the prescribed receiving tables. *)
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptDomainChoice Require Domain.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptFaithfulExtension Require Site Bindings Successor Endpoint.
From ManuscriptFaithfulReceiver Require Schedule Scheduled.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptObservationCost Require Import BoundedWalk.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation ext := (binary GExtend).

Theorem from_prefix G t tags a c W P V K D E U R S H Z
 (site : Site.original G t tags a c)
 (prefix : derives G (Contract.context t tags (t 20) (t 21) W P V K (a 0) (a 1) D E))
 (wf : derives G (VariablePremises.wf S H (a 2) D E))
 (source : derives G (model U R (Succ U))) (donor : derives G (TypingProgram.model S R (Succ U) H))
 (dst : derives G (model W P (Succ W))) (six : derives G (TypingProgram.model V P (Succ W) K))
 (raw_room : derives G (Le (Schedule.fee (Scheduled.seed t S)) W))
 (six_room : derives G (Le (Schedule.fee (Scheduled.seed t S)) V))
 (use : forall J f, mv G J f -> forall full mask,
    derives J (Domain.rows (act f t) (rn f tags) (rn f (a 0)) (rn f (a 1)) (rn f (a 4))
      (rn f (a 5)) (rn f c) full mask (rn f (a 6))) ->
    derives J (Contract.context (act f t) (rn f tags) (rn f (t 20)) (rn f (t 21))
      (rn f W) (rn f P) (rn f V) (rn f K) (rn f (a 3)) (ext (rn f (a 1)) (rn f (a 4)))
      (ext (rn f D) full) (ext (rn f E) (rn f (a 6)))) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
  eapply (Domain.at_extend _ _ _ _ _ _ (Site.world site) (Site.declaration site) (Site.guard site)
    (Successor.child_budget _ _ _ _ _ site)).
  intros J f m full mask saved. apply (use J f m full mask saved).
  pose (s := Site.under_source _ _ _ _ _ _ _ m site).
  pose (selected := Domain.selection _ _ _ _ _ _ _ _ _ _ _ saved).
  pose proof (m _ prefix) as relation. rewrite Contract.context_ren in relation.
  pose proof (m _ wf) as children. rewrite VariablePremises.wf_ren in children.
  pose proof (m _ source) as raw. pose proof (m _ dst) as receiving.
  rewrite model_rename in raw, receiving.
  pose proof (m _ donor) as old. pose proof (m _ six) as output.
  rewrite TypingViews.model_ren in old, output.
  pose proof (m _ raw_room) as rw. pose proof (m _ six_room) as sw.
  cbn [rename_formula] in rw,sw. rewrite Schedule.levels, ArithmeticTermTowerBounds.iterate_rename in rw,sw.
  pose (receiver := Scheduled.from_prefix J (act f t) (rn f tags) (act f a) (rn f c)
    (rn f W) (rn f P) (rn f V) (rn f K) (rn f D) (rn f E) full (rn f (a 6))
    (rn f U) (rn f R) (rn f S) (rn f H) s selected receiving output raw old
    ltac:(rewrite Schedule.levels; exact rw) ltac:(rewrite Schedule.levels; exact sw) children).
  exact (Endpoint.from_parent _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Bindings.Data _ _ _ _ _ _ _ _ _ _ _ _ _ _ s receiver relation selected)).
Qed.
Print Assumptions from_prefix.
