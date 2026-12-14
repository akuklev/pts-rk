(** Faithful lookup beneath a physical product or abstraction. The same
    chosen domain annotation appears in the tag evidence and in both writes. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments.
From ManuscriptDomainChoice Require Domain.
From ManuscriptFaithfulBinderFunds Require Binders.
From ManuscriptFaithfulBinderUse Require Source Board.
From ManuscriptFaithfulBinders Require Endpoint.
From ManuscriptFaithfulExtension Require Site.
From ManuscriptFaithfulReceiver Require Schedule Scheduled.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptSourceSix Require TaggerFunction.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation ext := (binary GExtend).
Local Abbreviation old t op := (fact (t 21) (Succ (t 20)) op).

Definition extended k t tags a W P V K D E full :=
 Contract.context t tags (t 20) (t 21) W P V K (a 3) (ext (a 1) (a 4))
   (ext D full) (ext E (Binders.dom_value k a)).

Local Lemma install G k t tags a c tail W P V K D E full mask b
 (s : Source.data G k t tags a c tail) (selected : Source.chosen G k t tags a c full mask)
 (prefix : derives G (Contract.context t tags (t 20) (t 21) W P V K (a 0) (a 1) D E))
 (dst : Site.receiver G t W P V K D E full (Binders.dom_value k a) b) :
 derives G (extended k t tags a W P V K D E full).
Proof.
  exact (ManuscriptFaithfulBinders.Endpoint.at_node G k t tags a c tail W P V K D E full
    (Binders.dom_value k a) b (Source.world s) (Source.parent s) (Source.location s)
    (Source.guard s) (Source.domain s) dst prefix (Domain.selection _ _ _ _ _ _ _ _ _ _ _ selected)).
Qed.

Local Lemma typed_at G S H n D E q x full F j (same : derives G (Eq x full))
 (typed : derives G (GradeInduction.typed S H n D E q x F j)) :
 derives G (GradeInduction.typed S H n D E q full F j).
Proof.
  eapply (ArithmeticCallArguments.facts_equal G H (Succ S) Rule [n;D;E;q;x;F;j]
    [n;D;E;q;full;F;j] eq_refl); [|exact typed].
  intros [|[|[|[|[|[|[|i]]]]]]] lim; cbn [length] in lim;
    first [exact same | apply eq_reflexivity | lia].
Qed.

Section Binder.
Context G (k : bool) (t : env) tags (a : env) c tail W P V K D E U R S H
 (world : Agreement.trace G t tags)
 (node : derives G (old t Tree [Binders.parent k a c tail;RuleGraph.label (Binders.rule k) a]))
 (occ : derives G (PhysicalOccurrence.occurs (t 20) (t 8) (Binders.parent k a c tail)))
 (guard : derives G (RuleGraph.guard (t 20) (t 21) (Binders.rule k) a))
 (decl : derives G (old t Tree [c;Physical.declaration (Binders.frame k a)]))
 (prefix : derives G (Contract.context t tags (t 20) (t 21) W P V K (a 0) (a 1) D E))
 (dst : derives G (model W P (Succ W))) (six : derives G (TypingProgram.model V P (Succ W) K))
 (src : derives G (model U R (Succ U))) (donor : derives G (TypingProgram.model S R (Succ U) H))
 (rw : derives G (Le (Schedule.fee (Scheduled.seed t S)) W))
 (sw : derives G (Le (Schedule.fee (Scheduled.seed t S)) V)).
Let site := Source.Node _ _ _ _ _ _ _ world node occ guard decl.
Let board := Board.Models _ _ _ _ _ _ _ _ _ _ dst six src donor rw sw.

Theorem from_prefix Z (wf : derives G (VariablePremises.wf S H (a 2) D E))
 (use : forall J f, mv G J f -> forall full mask,
    Source.chosen J k (act f t) (rn f tags) (act f a) (rn f c) full mask ->
    derives J (extended k (act f t) (rn f tags) (act f a) (rn f W) (rn f P)
      (rn f V) (rn f K) (rn f D) (rn f E) full) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
  eapply (ManuscriptFaithfulBinderUse.Source.choose G k t tags a c tail Z site).
  intros J f m full mask point selected. apply (use J f m full mask selected).
  pose proof (m _ prefix) as pre. rewrite Contract.context_ren in pre.
  pose proof (m _ wf) as children. rewrite VariablePremises.wf_ren in children.
  pose (fund := Board.move _ _ _ _ _ _ _ _ _ _ _ _ m board).
  exact (install _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ point selected pre
    (Board.from_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ point fund selected children)).
Qed.

Theorem from_typed x marks q F j Z
 (tag : derives G (SubjectTags.row (Storage.ceiling (t 0)) tags c x marks))
 (typed : derives G (GradeInduction.typed S H (a 2) D E q x F j))
 (use : forall J f, mv G J f -> forall full mask,
    Source.chosen J k (act f t) (rn f tags) (act f a) (rn f c) full mask ->
    derives J (extended k (act f t) (rn f tags) (act f a) (rn f W) (rn f P)
      (rn f V) (rn f K) (rn f D) (rn f E) full) ->
    derives J (VariablePremises.wf (rn f V) (rn f K) (Succ (rn f (a 2)))
      (ext (rn f D) full) (ext (rn f E) (Binders.dom_value k (act f a)))) ->
    derives J (rename_formula f Z)) : derives G Z.
Proof.
  eapply (ManuscriptFaithfulBinderUse.Source.choose G k t tags a c tail Z site).
  intros J f m full mask point selected.
  pose proof (m _ prefix) as pre. rewrite Contract.context_ren in pre.
  pose proof (m _ tag) as tagged. unfold SubjectTags.row in tagged. rewrite fact_rename in tagged.
  cbn [map rename_term] in tagged. rewrite TagPackets.ceiling_ren in tagged.
  pose (ready := Domain.ready _ _ _ _ _ _ _ _ _ _ _ selected).
  pose (same := TaggerFunction.unique _ _ _ _ _ _ _ _ (Agreement.tagger _ _ _ (Source.world point))
    tagged (and_left _ _ _ ready)).
  pose proof (m _ typed) as typing. unfold GradeInduction.typed in typing. rewrite fact_rename in typing.
  pose (aligned := typed_at _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ same) typing).
  pose (fund := Board.move _ _ _ _ _ _ _ _ _ _ _ _ m board).
  destruct (Board.with_children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ point fund selected
    (rn f q) (rn f F) (rn f j) aligned) as [receiver children].
  exact (use J f m full mask selected
    (install _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ point selected pre receiver) children).
Qed.
End Binder.
Print Assumptions from_prefix.
Print Assumptions from_typed.
