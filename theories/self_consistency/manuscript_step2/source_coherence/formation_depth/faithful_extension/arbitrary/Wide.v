(** Compare an arbitrary original-bank offer to a measured representative
    on the fixed trace. The offered certificate itself supplies its height. *)
From Stdlib Require Import List.
From ManuscriptFaithfulArbitrary Require Any Position.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptHeightEquality Require Formation TraceEntry Resources.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptLookupFull Require Rows.
From ManuscriptComparisonCases Require FormationAgreement PairLevel.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBoundedDigits.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).

Theorem equal G e tags K d C s n a p x l g y j
 (tr:Agreement.trace G e tags)(paid:derives G(Position.halves e))(tg:derives G(Rows.tags(e 20)K))
 (num:derives G(row(e 0)(e 1)Natural[d;n]))
 (offered:derives G(Faithful.formed(e 20)(e 21)K d C s a p x l g))
 (chosen:FormationChoice.selected G e tags d C s y j):
 derives G(And(Eq x y)(Eq g j)).
Proof.
 destruct chosen as [q b m k second right known].
 pose(entry:=Agreement.entry _ _ _ tr). pose(frame:=and_left _ _ _ entry).
 pose(env:=and_left _ _ _(and_right _ _ _ entry)).
 pose(mark:=and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
 pose(grow:=Formation.original_width _ (TraceEntry.initial e) (e 0) frame mark).
 pose(first:=Any.transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr (and_left _ _ _ frame)tg grow offered).
 pose(left:=Any.clock _ _ _ _ _ _ _ _ _ _ _ tr first).
 pose(span:=Position.covers _ _ _ _ _ entry paid(and_left _ _ _ offered)known).
 assert(md:derives G(PairLevel.resources e tags))by
  exact(and_intro _ _ _ env(and_intro _ _ _(Agreement.tagger _ _ _ tr)(Agreement.space _ _ _ tr))).
 eapply (ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ (Conversion.index e(Add p k)) _
   (Resources.tower _ _ env)span);intros I f z move fee pos.
 pose proof(move _ md)as bank;rewrite PairLevel.resources_ren in bank.
 pose proof(move _ span)as room;cbn [rename_formula]in room;rewrite Conversion.index_ren in room,pos.
 pose proof(move _ left)as hp;pose proof(move _ right)as hq;unfold Depth.tree in hp,hq;rewrite DepthView.row_ren in hp,hq.
 pose proof(move _ first)as f1;pose proof(move _ second)as f2;rewrite Choice.formed_ren in f1,f2.
 pose proof(move _ num)as dn;rewrite fact_rename in dn.
 pose(one:=and_right _ _ _ f1). pose(two:=and_right _ _ _ f2).
 pose(same:=FormationAgreement.from_formations I(act f e)(rn f tags)(rn f p)(rn f k)z(rn f p)(rn f q)
  (rn f d)(rn f C)(rn f s)(rn f a)(rn f b)(rn f n)(rn f x)(rn f l)(rn f y)(rn f m)(rn f g)(rn f j)
  bank room fee pos hp hq(and_left _ _ _ f1)(and_left _ _ _ f2)dn
  (and_left _ _ _(and_right _ _ _ one))(and_left _ _ _(and_right _ _ _ two))(and_left _ _ _ one)(and_left _ _ _ two)).
 exact(and_intro _ _ _(and_left _ _ _ same)(and_right _ _ _(and_right _ _ _ same))).
Qed.

Theorem read G e tags K W P V H d C D E idx s n a p x l g y j
 (tr:Agreement.trace G e tags)(paid:derives G(Position.halves e))(tg:derives G(Rows.tags(e 20)K))
 (num:derives G(row(e 0)(e 1)Natural[d;n]))
 (saved:derives G(Contract.context e tags(e 20)(e 21) W P V H d C D E))
 (lookup:derives G(row(e 20)(e 21) Lookup[C;idx;s]))
 (offered:derives G(Faithful.formed(e 20)(e 21)K d C s a p x l g))
 (chosen:FormationChoice.selected G e tags d C s y j):derives G(Faithful.output W P V H D E idx x g).
Proof.
 pose(same:=equal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr paid tg num offered chosen).
 refine(Choice.lookup _ _ _ _ _ _ _ _ _ _ _ _ _ (Contract.read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ saved lookup chosen)).
 apply and_intro;apply symmetry;[exact(and_left _ _ _ same)|exact(and_right _ _ _ same)].
Qed.
Print Assumptions equal.
Print Assumptions read.
