(** Restrict the quantified lookup, keeping the very same comparison bank,
    measured heights, tagger and destination telescope. *)
From Stdlib Require Import List.
From ManuscriptFaithfulArbitrary Require Address Literal.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptHeightEquality Require TraceEntry Formation.
From ManuscriptLookupFull Require Rows.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw w r:=(model w r(Succ w)).

Theorem restrict G t tags w r W P V K d C D E
 (entry:derives G(TraceEntry.entry t))(src:derives G(raw w r))(inc:le G w(t 20))
 (saved:derives G(Contract.context t tags(t 20)(t 21)W P V K d C D E)):
 derives G(Contract.context t tags w r W P V K d C D E).
Proof.
 pose(old:=and_left _ _ _(and_left _ _ _ entry)).
 apply Contract.put;intros J f m v input.
 pose proof(m _ saved)as table0;rewrite Contract.context_ren in table0.
 pose proof(m _ src)as small;pose proof(m _ old)as big;rewrite model_rename in small,big.
 pose(hit:=and_left _ _ _ input). pose(chosen:=and_right _ _ _ input).
 pose(physical:=ArithmeticModelCarrier.original_fact J (rn f w)(rn f(t 20))(rn f r)(rn f(t 21))
   Lookup[rn f C;v 0;v 1](m _ inc)small big hit).
 eapply(Contract.read J(act f t)(rn f tags)(rn f(t 20))(rn f(t 21)) _ _ _ _ _ _ _ _
   (v 0)(v 1)(v 4)(v 6)table0 physical).
 exact(FormationChoice.Select _ _ _ _ _ _ _ _ (v 3)(v 2)(v 5)(v 7)
   (and_left _ _ _ chosen)(and_left _ _ _(and_right _ _ _ chosen))(and_right _ _ _(and_right _ _ _ chosen))).
Qed.

Theorem literal G t tags w r k W P V K d C D E
 (tr:Agreement.trace G t tags)(src:derives G(raw w r))(tg:derives G(Rows.tags w k))
 (inc:le G w(t 20))(room:derives G(Address.fits w(t 8)))
 (saved:derives G(Contract.context t tags(t 20)(t 21)W P V K d C D E)):
 derives G(Faithful.faithful w r k W P V K d C D E).
Proof.
 pose(entry:=Agreement.entry _ _ _ tr).
 pose(mark:=and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
 pose(grow:=Formation.original_width _ (TraceEntry.initial t)(t 0)(and_left _ _ _ entry)mark).
 exact(Literal.from_measured _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr src tg (transitive _ _ _ _ inc grow)room
  (restrict _ _ _ _ _ _ _ _ _ _ _ _ _ entry src inc saved)).
Qed.

Lemma root_width G t (entry:derives G(TraceEntry.entry t)):le G(t 8)(t 20).
Proof.
 pose(root:=and_left _ _ _(and_right _ _ _(and_left _ _ _ entry))).
 exact(Payment.within _ _ _ _ _ 0(and_right _ _ _ root)).
Qed.
Print Assumptions restrict.
Print Assumptions literal.
Print Assumptions root_width.
