(** The actual context occurrence supplies a measured representative for
    every lookup. The comparison can therefore consume the unmeasured
    seven-field premise at the entire original source bank. *)
From Stdlib Require Import List.
From ManuscriptFaithfulArbitrary Require Position Scope Wide.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFaithfulDispatch Require Introduce.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptLookupCaller Require AtTrace.
From ManuscriptLookupInduction Require Query.
From ManuscriptFormationOffer Require Measured Publish.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptShiftComparison Require Recorded.
From ManuscriptLookupFull Require Rows.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptArithmeticDecoration Require TagInductionRules.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceContextOrigin.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Lemma choice G e tags kind d C v c idx X (tr:Agreement.trace G e tags)
 (old:derives G(row(e 20)(e 21)Tree[c;Query.Origin.form kind d C v]))
 (site:derives G(PhysicalOccurrence.occurs(e 20)(e 8)c))
 (lookup:derives G(row(e 20)(e 21) Lookup[C;idx;X])):
 derives G(Measured.result(Trace.target e tags d C X (e 8))).
Proof.
 pose(entry:=Agreement.entry _ _ _ tr).
 pose(src:=and_left _ _ _(and_right _ _ _ entry)).
 pose(selected:=AtTrace.at_lookup _ _ _ _ _ _ _ _ _ entry old site lookup).
 pose(cap:=PhysicalOccurrence.below_root _ _ _ _ (Scope.root_width _ _ entry)(Payment.within _ _ _ _ _ 0 old)site).
 assert(has:derives G(Measured.result(Trace.target e tags d C X c))).
 { eapply(Publish.from_stage _ _ (e 0)).
   - exact(and_intro _ _ _(Resources.original _ _ src)(and_intro _ _ _(Agreement.tagger _ _ _ tr)(Resources.depth _ _ src))).
   - apply reflexive.
   - eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|]. do 7 eapply and_right;exact entry.
   - exact selected. }
 eapply(Measured.read _ _ _ has);intros J f m a data;rewrite Measured.moved.
 eapply(Measured.put J _ (a 0)(a 1)(a 2)(a 3)(a 4)(a 5)).
 - exact(and_left _ _ _ data).
 - exact(and_left _ _ _(and_right _ _ _ data)).
 - exact(transitive _ _ _ _ (and_right _ _ _(and_right _ _ _ data))(m _ cap)).
Qed.

Theorem literal G e tags K W P V H d C D E kind v c n (tr:Agreement.trace G e tags)
 (paid:derives G(Position.halves e))(tg:derives G(Rows.tags(e 20)K))
 (num:derives G(row(e 0)(e 1)Natural[d;n]))
 (old:derives G(row(e 20)(e 21)Tree[c;Query.Origin.form kind d C v]))
 (site:derives G(PhysicalOccurrence.occurs(e 20)(e 8)c))
 (saved:derives G(Contract.context e tags(e 20)(e 21)W P V H d C D E)):
 derives G(Faithful.faithful(e 20)(e 21)K W P V H d C D E).
Proof.
 apply Introduce.put;intros J f m p _ incoming.
 pose(tr0:=Recorded.trace_move _ _ _ _ _ m tr).
 pose proof(m _ old)as row0;rewrite fact_rename in row0;cbn [map]in row0;rewrite Query.Origin.form_rename in row0.
 pose proof(m _ site)as pos;rewrite PhysicalOccurrence.occurs_ren in pos.
 pose(found:=and_left _ _ _ incoming).
 pose(choices:=choice J(act f e)(rn f tags)kind(rn f d)(rn f C)(rn f v)(rn f c)(p 0)(p 1)tr0 row0 pos found).
 eapply(Measured.read _ _ _ choices);intros I g u a data;rewrite Introduce.output_ren.
 pose(tr1:=Recorded.trace_move _ _ _ _ _ u tr0).
 pose proof(m _ saved)as contract;rewrite Contract.context_ren in contract.
 pose proof(u _ contract)as table0;rewrite Contract.context_ren in table0.
 pose proof(m _ tg)as tag0;unfold Rows.tags in tag0;rewrite TagInductionRules.model_ren in tag0.
 pose proof(u _ tag0)as tag1;rewrite TagInductionRules.model_ren in tag1.
 pose proof(m _ num)as n0;rewrite fact_rename in n0;pose proof(u _ n0)as n1;rewrite fact_rename in n1.
 pose proof(u _ found)as hit;rewrite fact_rename in hit.
 pose proof(u _ (and_right _ _ _ incoming))as formed;rewrite Choice.formed_ren in formed.
 eapply(Wide.read I(act g(act f e))(rn g(rn f tags)) _ _ _ _ _ _ _ _ _ _ _
   (rn g(rn f n))(rn g(p 2))(rn g(p 3)) _ (rn g(p 5)) _ (a 2)(a 4)tr1
   (u _ (m _ paid))tag1 n1 table0 hit formed).
 exact(FormationChoice.Select I (act g(act f e)) (rn g(rn f tags)) (rn g(rn f d)) (rn g(rn f C)) (rn g(p 1)) (a 2) (a 4) (a 1)(a 0)(a 3)(a 5)
   (and_left _ _ _ data)(and_left _ _ _(and_right _ _ _ data))(and_right _ _ _(and_right _ _ _ data))).
Qed.
Print Assumptions choice.
Print Assumptions literal.
