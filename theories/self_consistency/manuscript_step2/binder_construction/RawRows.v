(** Recover the full original binder site in a fixed larger checker.
    The three cancelling Substitute rows are outputs. *)
From SubstitutionBinders Require Import Ops.
From BinderConstruction Require Geometry Index Recover SourceTree PhysicalCut ChangedBinder.
From SignedPacket Require Graft.
From RetainedCut Require Seed.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticRawSubstitutionModelSyntax
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSubstitutionComposition ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation rel S W := (fact S (Succ W)).
Local Abbreviation rn := rename_term.
Definition carrier P := Add P (ArithmeticRawSubstitutionModelSyntax.target P).
Lemma carrier_ren P f : rn f(carrier P)=carrier(rn f P).
Proof. unfold carrier;cbn [rename_term];rewrite ArithmeticRawSubstitutionModelSyntax.target_rename;reflexivity. Qed.
Definition site S W v := And(SourceTree.rows v S W)(PhysicalCut.guards S W (SourceTree.cut_slots v)).
Lemma same S W v u (agree:forall i,v i=u i) : site S W v=site S W u.
Proof. unfold site,SourceTree.rows,SourceTree.syntax_rows,PhysicalCut.guards,PhysicalCut.sites,SourceTree.cut_slots.
 cbn [map fst snd SubstRules.assign nth formulas];repeat rewrite agree;reflexivity. Qed.
Theorem finish G P T W S v (md:derives G(model P T (Succ P))) (big:derives G(model W S (Succ W)))
 (le:derives G(Le P W)) (room:derives G(Le (ArithmeticRawSubstitutionModelSyntax.target P) W))
 (h:derives G(Geometry.prepared T P v)) : derives G(site S W v).
Proof.
 pose(initial:=and_left _ _ _ h). pose(more:=and_right _ _ _ h).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G P W T S op xs le md big).
 assert(idx:derives G(Index.at_index W S Zero ChangedBinder.newest)).
 { eapply (Index.put _ _ _ _ _ (nc 0));[apply eq_reflexivity|apply copy;slot 16 initial]. }
 assert(recover:forall t x, derives G(rel T P Shift[Succ Zero;t;x])->
    derives G(rel T P Scope[Succ(Succ(v 0));x])->derives G(rel S W Substitute[Zero;ChangedBinder.newest;x;t])).
 { intros t x sh sc. eapply (Recover.construct G P T W S (Succ(v 0)) Zero _ t x md big le room idx);
   [slot 5 more|exact sc|apply zero|exact sh]. }
 apply and_intro;[exact(Geometry.promote _ _ _ _ _ _ le md big initial)|].
 unfold PhysicalCut.guards,SourceTree.cut_slots,PhysicalCut.sites;cbn [map fst snd formulas nth SubstRules.assign].
 do 6 (apply and_intro;[apply copy;first[slot 0 more|slot 1 more|slot 2 more|slot 3 more|slot 4 more|slot 5 more]|]).
 do 3 (apply and_intro;[eapply recover;first[slot 10 initial|slot 11 initial|slot 12 initial|slot 6 more|slot 7 more|slot 8 more]|]).
 apply eq_reflexivity.
Qed.
Theorem named G Q R T S v (P:=Seed.pad Q) (W:=carrier P)
 (md:derives G(model Q R (Succ Q))) (mid:derives G(model P T (Succ P))) (big:derives G(model W S (Succ W)))
 (src:derives G(Geometry.depths R Q v)) (ops:derives G(Geometry.images R Q v)) : derives G(site S W v).
Proof. eapply (finish _ _ _ _ _ _ mid big);[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|].
 exact(Geometry.prepare _ _ _ _ _ md mid src ops). Qed.
Print Assumptions finish.
Print Assumptions named.
