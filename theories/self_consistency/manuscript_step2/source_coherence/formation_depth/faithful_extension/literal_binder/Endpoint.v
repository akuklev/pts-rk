(** On the source opening selected by the guarded matrix, both lookup
    contracts use the same domain annotation selected by this binder. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypedSourceTreeViews.
From ManuscriptFaithfulFamily Require Family.
From ManuscriptFaithfulBinderFunds Require Binders.
From ManuscriptFaithfulBinderUse Require Source Board Endpoint.
From ManuscriptFaithfulArbitrary Require Opening.
From ManuscriptFaithfulReceiver Require Schedule Scheduled.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptArithmeticDecoration Require TagInductionRules.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptLookupFull Require Rows.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).

Lemma label_ren k a f:rn f(Family.label k a)=Family.label k(act f a).
Proof. unfold Family.label;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename,
 ArithmeticArgumentPruning.unary_rename;destruct k;reflexivity. Qed.

Theorem from_prefix G k t tags source_tags a c p tail W P V K D E U R S H Z
 (opened:Opening.root G t tags source_tags)(s:Source.data G k t tags a c(p::tail))
 (child:derives G(fact(t 21)(Succ(t 20))Tree[p;Family.label k a]))
 (b:Board.models G t W P V K U R S H)
 (prefix:derives G(Contract.context t tags(t 20)(t 21)W P V K(a 0)(a 1)D E))
 (wf:derives G(VariablePremises.wf S H(a 2)D E))
 (use:forall J f,mv G J f->forall full mask,
  Source.chosen J k(act f t)(rn f tags)(act f a)(rn f c)full mask->
  derives J(ManuscriptFaithfulBinderUse.Endpoint.extended k(act f t)(rn f tags)(act f a)
   (rn f W)(rn f P)(rn f V)(rn f K)(rn f D)(rn f E)full)->
  derives J(Faithful.faithful(rn f(t 20))(rn f(t 21))(rn f source_tags)(rn f W)(rn f P)(rn f V)(rn f K)
    (rn f(a 3))(ext(rn f(a 1))(rn f(a 4)))(ext(rn f D)full)(ext(rn f E)(Binders.dom_value k(act f a))))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct b as [dst six src donor rw sw].
 eapply(ManuscriptFaithfulBinderUse.Endpoint.from_prefix G k t tags a c(p::tail)W P V K D E U R S H
 (Source.world s)(Source.parent s)(Source.location s)(Source.guard s)(Source.domain s)prefix dst six src donor rw sw Z wf).
 intros J f m full mask chosen measured. apply(use J f m full mask chosen measured).
 pose(site:=Source.move _ _ _ _ _ _ _ _ _ m s).
 pose proof(m _ child)as family;rewrite fact_rename in family;cbn [map]in family;rewrite label_ren in family.
 pose proof(m _ (Opening.original_tags opened))as sm;unfold Rows.tags in sm;rewrite TagInductionRules.model_ren in sm.
 exact(Family.literal J k(act f t)(rn f tags)(act f a)(rn f c)(rn f p)(map(rn f)tail)
 (rn f source_tags)(rn f W)(rn f P)(rn f V)(rn f K)(ext(rn f D)full)(ext(rn f E)(Binders.dom_value k(act f a)))
 site(m _ (Opening.halves opened))sm family measured).
Qed.
Print Assumptions from_prefix.
