(** Transfer the exact offered formation, including its tagger data, from
    the quantified source bank to the fixed comparison trace. *)
From Stdlib Require Import List.
From ManuscriptFaithfulArbitrary Require Address.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptLookupFull Require Carry Rows.
From ManuscriptHeightEquality Require Resources TraceEntry.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Lemma transfer G t tags W R K d C s a p x l g (tr:Agreement.trace G t tags)
 (src:derives G(raw W R))(tg:derives G(Rows.tags W K))(inc:le G W(t 0))
 (offered:derives G(Faithful.formed W R K d C s a p x l g)):
 derives G(Faithful.formed(t 0)(t 1)tags d C s a p x l g).
Proof.
 pose(entry:=Agreement.entry _ _ _ tr).
 pose(dst:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry))).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G W(t 0)R(t 1)op xs inc src dst).
 apply and_intro;[apply copy;exact(and_left _ _ _ offered)|].
 apply and_intro;[apply copy;exact(and_left _ _ _(and_right _ _ _ offered))|].
 exact(Carry.ready _ _ _ _ _ _ _ _ inc tg(Agreement.tagger _ _ _ tr)(and_right _ _ _(and_right _ _ _ offered))).
Qed.
Lemma clock G t tags d C s a p x l g (tr:Agreement.trace G t tags)
 (offered:derives G(Faithful.formed(t 0)(t 1)tags d C s a p x l g)):
 derives G(Depth.tree(t 18)(t 19)p p).
Proof.
 pose(entry:=Agreement.entry _ _ _ tr). pose(data:=and_left _ _ _(and_right _ _ _ entry)).
 refine(Original.from_tree _ _ _ _ _ p _ (Resources.original _ _ data)(Resources.depth _ _ data) _ (and_left _ _ _ offered)).
 do 7 eapply and_right;exact entry.
Qed.
Theorem select G t tags W R K d C s a p x l g (tr:Agreement.trace G t tags)
 (src:derives G(raw W R))(tg:derives G(Rows.tags W K))(inc:le G W(t 0))
 (room:derives G(Address.fits W(t 8)))(offered:derives G(Faithful.formed W R K d C s a p x l g)):
 FormationChoice.selected G t tags d C s x g.
Proof.
 pose(fm:=transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr src tg inc offered).
 exact(FormationChoice.Select _ _ _ _ _ _ _ _ p a l p fm(clock _ _ _ _ _ _ _ _ _ _ _ tr fm)
  (Address.key _ _ _ _ _ _ room(and_left _ _ _ offered))).
Qed.
Theorem equal G t tags W R K d C s n a p x l g y j (tr:Agreement.trace G t tags)
 (src:derives G(raw W R))(tg:derives G(Rows.tags W K))(inc:le G W(t 0))(room:derives G(Address.fits W(t 8)))
 (num:derives G(row(t 0)(t 1)Natural[d;n]))(offered:derives G(Faithful.formed W R K d C s a p x l g))
 (chosen:FormationChoice.selected G t tags d C s y j):derives G(And(Eq x y)(Eq g j)).
Proof. exact(FormationChoice.compare _ _ _ _ _ _ _ _ _ _ _ tr num
 (select _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr src tg inc room offered)chosen). Qed.
Print Assumptions select.
Print Assumptions equal.
