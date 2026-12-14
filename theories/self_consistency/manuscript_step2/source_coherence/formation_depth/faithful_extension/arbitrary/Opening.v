(** Open the actual cut matrix once. Both taggers, the selected bottom
    formation and the comparison depth table belong to this opening. *)
From Stdlib Require Import List Lia.
From ManuscriptFaithfulArbitrary Require Matrix Tables Position Physical.
From ManuscriptMeasuredBottom Require Tagged.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptLookupFull Require Rows.
From ManuscriptLookupInduction Require Query.
From ManuscriptArithmeticElaboration Require Allocation PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagInductionRules Storage TagPackets.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk.
From SourceInduction Require OriginalPackets.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerArithmetization ArithmeticDoubleTowerDomain ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Record root G (t:env) tags k := Root {
 world:Agreement.trace G t tags;
 halves:derives G(Position.halves t);
 scheduled:derives G(Tagged.pair t tags);
 tag_bill:derives G(Le tags(t 17));
 original_tags:derives G(Rows.tags(t 20)k);
 original_bill:derives G(Le k(OriginalPackets.capacity(Storage.ceiling(t 20))))
}.
Arguments world {_ _ _ _} _.
Arguments halves {_ _ _ _} _.
Arguments original_tags {_ _ _ _} _.

Local Lemma tag G t Z (entry:derives G(TraceEntry.entry t))(space:derives G(TraceEntry.comparison_room t))
 (high:derives G(Position.halves t))
 (use:forall J f,mv G J f->forall tags k,root J(act f t)tags k->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Allocation.tags G(t 20));intros J f k m kb small.
 pose proof(m _ entry)as first;rewrite TraceEntry.entry_ren in first.
 eapply(Tagged.from_entry J(act f t) _ first);intros I g tags u price bottom.
 pose(next:=Allocation.compose _ _ _ _ _ m u).
 pose proof(next _ entry)as final;rewrite TraceEntry.entry_ren in final.
 pose proof(next _ space)as room;rewrite TraceEntry.comparison_room_ren in room.
 pose proof(u _ small)as tagger;rewrite TagInductionRules.model_ren in tagger.
 change(derives I(Rows.tags(rn g(rn f(t 20)))(rn g k)))in tagger;rewrite rename_term_comp in tagger.
 pose proof(u _ kb)as ticket.
 change(derives I(Le(rn g k)(OriginalPackets.capacity(rn g(Storage.ceiling(rn f(t 20)))))))in ticket.
 rewrite TagPackets.ceiling_ren,rename_term_comp in ticket.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use I _ next tags(rn g k)).
 unfold Tagged.pair,act in bottom;rewrite !rename_term_comp in bottom.
 constructor;[constructor;[exact final|exact room|exact(and_left _ _ _ bottom)]|
   exact(next _ high)|exact bottom|unfold act in price;rewrite rename_term_comp in price;exact price|exact tagger|exact ticket].
Qed.

Theorem from_matrix G Z (cut:derives G(ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0))
 (accepted:derives G(embed ArithmeticCheckerArithmetization.A))
 (use:forall J f,mv G J f->forall (e t:env) tags k,
   e 0=rn f(Var 0)->e 7=rn f(Var 1)->Tables.kept t e->
   root J t tags k->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Matrix.from_matrix _ _ cut accepted);intros J f m e w p frame high.
 eapply(Tables.from_frame J e _ frame high);intros I g u t align halves room entry.
 eapply(tag I t _ entry room halves);intros L j n tags k opened.
 pose(v:=Allocation.compose _ _ _ _ _(Allocation.compose _ _ _ _ _ m u)n).
 rewrite !ArithmeticDomainSyntax.rename_formula_comp;apply(use L _ v (act j(act g e))(act j t)tags k).
 - unfold act;rewrite w;reflexivity.
 - unfold act;rewrite p;reflexivity.
 - destruct align as [first [second rest]].
   split;[unfold act at 1;rewrite first;reflexivity|]. split;[unfold act at 1;rewrite second;reflexivity|].
   intros i lo hi;unfold act at 1;rewrite(rest i lo hi);reflexivity.
 - exact opened.
Qed.

Theorem at_context G t tags k W P V K d C D E kind v c n (o:root G t tags k)
 (num:derives G(fact(t 1)(Succ(t 0))Natural[d;n]))
 (old:derives G(fact(t 21)(Succ(t 20))Tree[c;Query.Origin.form kind d C v]))
 (site:derives G(PhysicalOccurrence.occurs(t 20)(t 8)c))
 (saved:derives G(Contract.context t tags(t 20)(t 21)W P V K d C D E)):
 derives G(Faithful.faithful(t 20)(t 21)k W P V K d C D E).
Proof. exact(Physical.literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (world o)(halves o)(original_tags o)num old site saved). Qed.
Print Assumptions from_matrix.
Print Assumptions at_context.
