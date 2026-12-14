(** At depth zero insertion at the newest end is insertion at the oldest end.
    Reuse the full six-rule induction with an arbitrary one-declaration
    receiver. The physical proof and both wires survive literally. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedFutureInsertionEnvelope ArithmeticNormalLookupValues ArithmeticCountedModelCarrier
 ArithmeticStandardProgressSetup ArithmeticPairSquaring ArithmeticSerializationSyntax.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptProbeTelescope Require Weakening WeakState ContextSize LookupMap.
From ManuscriptOperandWeakening Require Result.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation ext:=TypingProgram.extend.
Theorem weaken G p LV LH X O C j c u h A g
 (bank:derives G(WeakState.resources p))(oldlabels:derives G(CertificateLabels.model LV LH))
 (newlabels:derives G(CertificateLabels.model X O))(wide:derives G(Le LV X))
 (types:derives G(Le(ext empty C)(ContextSize.seed(p 0))))(grades:derives G(Le(ext empty j)(ContextSize.seed(p 0))))
 (wf:derives G(VariablePremises.wf(p 4)(p 5)(Succ Zero)(ext empty C)(ext empty j)))
 (serial:derives G(ArithmeticSerializationSyntax.certificate(p 6)(p 7)(ext empty C)))
 (src:derives G(CertificateLabels.paired LV LH(p 0)(p 1)Zero empty empty c u h A g)):
 derives G(CertificateLabels.paired X O(p 4)(p 5)(Succ Zero)(ext empty C)(ext empty j)c u h A g).
Proof.
 pose(tab:=and_left _ _ _ bank).
 assert(old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))by exact(and_left _ _ _ tab).
 assert(raw:derives G(model(p 3)(p 2)(Succ(p 3))))by exact(and_left _ _ _(and_right _ _ _ tab)).
 apply and_intro.
 - apply(Weakening.from_typing G p Zero empty empty c u A g _ _ bank(and_left _ _ _ src)).
   apply and_intro;[apply and_intro;apply ArithmeticFusedFutureInsertionEnvelope.enter;assumption|].
   apply and_intro;[exact wf|apply and_intro;[exact serial|apply and_intro]].
   + apply LookupMap.pack;intros J f mv i U look;pose proof(mv _ raw)as r;rewrite model_rename in r.
     apply false_elim;eapply ArithmeticNormalLookupValues.empty_lookup;[exact r|exact look].
   + apply LookupMap.pack;intros J f mv i U look;pose proof(mv _ old)as s;rewrite TypingViews.model_ren in s.
     eapply HeadFacts.empty_lookup;[exact s|exact look].
 - eapply(ArithmeticCountedModelCarrier.relative_fact _ CertificateLabels.program LV Zero Zero LH X Zero Zero O);
   [exact wide|apply reflexive|apply ArithmeticStandardProgressSetup.included_identity|exact oldlabels|exact newlabels|exact(and_right _ _ _ src)].
Qed.
Print Assumptions weaken.
