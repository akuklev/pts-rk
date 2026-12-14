(** Allocate the literal original checker and its own subject tagger at
    the root key. Every tree admitted there has a legitimate capped height. *)
From SourceInduction Require OriginalPackets.
From ManuscriptFaithfulArbitrary Require Address Scope.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptShiftComparison Require Recorded.
From ManuscriptLookupFull Require Rows.
From ManuscriptArithmeticElaboration Require Allocation.
From ManuscriptArithmeticDecoration Require Storage TagPackets.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticModelCarrier.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw w r:=(model w r(Succ w)).

Theorem at_root G t tags W P V K d C D E Z (tr:Agreement.trace G t tags)
 (saved:derives G(Contract.context t tags(t 20)(t 21)W P V K d C D E))
 (use:forall J f,mv G J f->forall r k,
   derives J(Le r(OriginalPackets.capacity(rn f(t 8))))->
   derives J(Le k(OriginalPackets.capacity(Storage.ceiling(rn f(t 8)))))->
   derives J(raw(rn f(t 8))r)->derives J(Rows.tags(rn f(t 8))k)->
   derives J(Faithful.faithful(rn f(t 8))r k(rn f W)(rn f P)(rn f V)(rn f K)(rn f d)(rn f C)(rn f D)(rn f E))->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(OriginalPackets.at_model G(t 8));intros J f r m rb src.
 eapply(Allocation.tags J(rn f(t 8)));intros I g k u kb tagger.
 pose(next:=Allocation.compose _ _ _ _ _ m u).
 pose proof(u _ src)as actual;rewrite model_rename in actual; change (derives I(raw(rn g(rn f(t 8)))(rn g r))) in actual.
 pose proof(next _ saved)as relation;rewrite Contract.context_ren in relation.
 pose(both:=Recorded.trace_move _ _ _ _ _ next tr).
 pose proof(u _ rb)as fee.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I _ next(rn g r)k).
 - change(derives I(Le(rn g r)(OriginalPackets.capacity(rn g(rn f(t 8))))))in fee.
   rewrite ArithmeticEquality.rename_term_comp in fee;exact fee.
 - rewrite ArithmeticEquality.rename_term_comp in kb;exact kb.
 - rewrite ArithmeticEquality.rename_term_comp in actual;exact actual.
 - rewrite ArithmeticEquality.rename_term_comp in tagger;exact tagger.
 - rewrite ArithmeticEquality.rename_term_comp in actual,tagger.
   eapply Scope.literal;[exact both|exact actual|exact tagger|exact(Scope.root_width _ _ (Agreement.entry _ _ _ both))|
     apply Address.from_width,reflexive|exact relation].
Qed.
Print Assumptions at_root.
