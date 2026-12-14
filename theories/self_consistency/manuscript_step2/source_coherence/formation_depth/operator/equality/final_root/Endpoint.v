(** Write at any empty-context occurrence in the supplied root receiver.
    Only the certificate existential changes its bound on return. *)
From Stdlib Require Import List.
From ManuscriptFinalRoot Require Digit Prefix Ceiling.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptWholeRoot Require Writer Readback Payload.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFaithfulMeasured Require Empty.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptHeightEquality Require Formation.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagPackets Storage RuleStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require HeadFacts.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation empty:=HeadFacts.empty.
Section FromWriters.
Variable write:forall k,Walk.writer k.
Theorem at_digit G e tags z R H K c t T x l v local
 (M:Writer.models G e tags z R H K)(tree:derives G(Writer.original e c t T))(pos:derives G(Writer.position e c))
 (wire:derives G(TagPackets.ready_formula(e 0)tags c x l))(chosen:derives G(Writer.selected e tags c T v))
 (digit:derives G(Request.stage e c local))(fee:le G(Workspace.price(Storage.ceiling(e 0)))local)(up:le G local z):
 derives G(Writer.written z H K x l(v 2)(v 4)).
Proof.
 destruct M as [entry cmp mark tagsM raw six labels].
 pose(src:=and_left _ _ _(and_left _ _ _ entry)).
 pose(oldwidth:=Formation.original_width _ _ _(and_left _ _ _ entry)(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
 pose(croot:=Digit.below _ _ _ _ _ entry tree pos).
 pose(b:=Storage.ceiling(e 0)).
 pose(large:=transitive _ _ _ _ fee up).
 pose(bz:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)large).
 pose(wb:=RuleStorage.carrier G(e 0)).
 pose(args:=Ceiling.registers e z R H K local t T x l v).
 pose(env:=Ceiling.env_for e tags z R H K).
 pose(fits:=Ceiling.fits G e tags z R H K c local t T x l v tree wire chosen oldwidth bz up).
 pose(world:=Agreement.Trace G e tags entry cmp tagsM).
 pose(d0:=Prefix.zero_at _ _ _ _ _ _ _ _ _ _ src tagsM tree(and_left _ _ _ wire)).
 pose(cx:=Prefix.telescope G z R H b six large).
 pose(empty_wf:=Empty.empty G e tags(e 20)(e 21)z R z H(nc 0)empty empty src).
 pose(em:=transitive _ _ _ _ (snd(fst(CutCodomain.label_fields _ _ _ _ _ _ _ _ tree)))(transitive _ _ _ _ oldwidth wb)).
 assert(req:derives G(Request.inputs e tags c args)).
 { apply and_intro;[exact(and_intro _ _ _ tree(and_intro _ _ _ pos(and_left _ _ _ wire)))|].
   apply and_intro;[exact(and_intro _ _ _(and_left _ _ _ chosen)
    (and_intro _ _ _(and_left _ _ _(and_right _ _ _ chosen))(transitive _ _ _ _ (and_right _ _ _(and_right _ _ _ chosen))croot)))|].
   apply and_intro;[exact(and_intro _ _ _ d0(and_intro _ _ _ cx empty_wf))|].
   apply and_intro;[exact(and_intro _ _ _ raw(and_intro _ _ _ six labels))|].
   unfold Request.funds. repeat apply and_intro;first[exact digit|apply reflexive|exact em|exact up|exact fee|exact(transitive _ _ _ _ wb bz)]. }
 pose(done0:=Walk.run write G env c args world fits req).
 eapply(Request.read G args _ done0);intros J f m cert bound paired;rewrite Payload.moved.
 exact(Payload.put _ _ _ _ cert _ _ _ _ paired).
Qed.

Theorem at_occurrence:Writer.at_occurrence.
Proof.
 intros G e tags z R H K c t T x l v M tree pos wire chosen.
 pose(entry:=Writer.entry _ _ _ _ _ _ _ M).
 eapply(Digit.open_at G e c z _ entry(Writer.mark _ _ _ _ _ _ _ M)(Digit.below _ _ _ _ _ entry tree pos)).
 intros J f m local digit fee up;rewrite Payload.moved.
 pose proof(m _ tree)as old;unfold Writer.original in old;rewrite fact_rename in old;cbn [map]in old;
 rewrite ArithmeticTypedSourceTreeViews.tj_rename in old.
 pose proof(m _ pos)as where0;unfold Writer.position in where0;rewrite PhysicalOccurrence.occurs_ren in where0.
 pose proof(m _ wire)as tag;rewrite TagPackets.formula_ren in tag.
 pose proof(m _ chosen)as selected;rewrite Readback.selected_ren in selected.
 exact(at_digit J(act f e)(rn f tags)(rn f z)(rn f R)(rn f H)(rn f K)(rn f c)(rn f t)(rn f T)(rn f x)(rn f l)
  (act f v)local(Writer.move _ _ _ _ _ _ _ _ _ m M)old where0 tag selected digit fee up).
Qed.
End FromWriters.
Print Assumptions at_digit.
Print Assumptions at_occurrence.
