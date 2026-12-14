From ManuscriptFaithfulArbitrary Require Address Any.
From ManuscriptFaithfulDispatch Require Introduce.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptLookupFull Require Rows.
From ManuscriptShiftComparison Require Recorded.
From ManuscriptArithmeticDecoration Require TagInductionRules.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Theorem from_measured G t tags w r k W P V K d C D E
 (tr:Agreement.trace G t tags)(src:derives G(model w r(Succ w)))(tg:derives G(Rows.tags w k))
 (inc:derives G(Le w(t 0)))(room:derives G(Address.fits w(t 8)))
 (saved:derives G(Contract.context t tags w r W P V K d C D E)):
 derives G(Faithful.faithful w r k W P V K d C D E).
Proof.
 apply Introduce.put;intros J f m v _ offer.
 pose proof(m _ saved)as map0;rewrite Contract.context_ren in map0.
 pose proof(m _ src)as raw;rewrite model_rename in raw.
 pose proof(m _ tg)as tagger;unfold Rows.tags in tagger;rewrite TagInductionRules.model_ren in tagger.
 pose proof(m _ room)as fee;rewrite Address.moved in fee.
 exact(Contract.read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ map0(and_left _ _ _ offer)
  (Any.select _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Recorded.trace_move _ _ _ _ _ m tr)raw tagger(m _ inc)fee(and_right _ _ _ offer))).
Qed.
Print Assumptions from_measured.
