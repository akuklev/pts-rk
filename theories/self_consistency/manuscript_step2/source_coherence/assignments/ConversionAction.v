(** Left conversion for comparison after an arbitrary cut. Substitution acts
    on the original equality child before reversal and composition with the
    typing child. Both children may use the full incoming digit. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceAssignments Require CutPacket Raising.
From ManuscriptUntaggedEquality Require StagePacket StagePrices PriorOccurrence SmallReceiver StructuralSteps MiddleStep Midpoint.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage Storage.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTreeCodes.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation pay := SmallReceiver.budget.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation conv := SubjectTags.conversion_case.

Lemma fits G z : derives G(Le(pay(pay(it 2120 z)))(it 16384 z)).
Proof. unfold SmallReceiver.budget;rewrite <-!ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia). Qed.

Theorem left G p a tag other U (e:=Raising.sites_of p) (z:=p 7)
 (data:CutPacket.inputs G p a)(six_fee:derives G(Le(Midpoint.fee(p 0))(p 5)))
 (middle:derives G(row(p 0)(p 1)Scope[a 0;a 5]))
 (edge:derives G(StagePacket.packet e z(Succ(a 0))(a 3)(a 4)))
 (child:derives G(And(Eq tag other)(StagePacket.packet e z(a 0)(a 5)U))) :
 derives G(And(Eq tag other)(StagePacket.packet e(it 16384 z)(a 0)(a 6)U)).
Proof.
 pose(v:=it 2120 z).
 pose(wide:=CutPacket.site_six _ _ _ data).
 pose(inc:=ArithmeticTermTowerBounds.increasing 2120 G z).
 pose(raised:=transitive _ _ _ _ wide inc).
 pose(acted:=CutPacket.from_rows G p a data edge).
 pose(back:=StructuralSteps.reverse G e v (a 0)(a 5)(a 6) raised acted).
 pose(bill:=ArithmeticTermTowerBounds.increasing StagePrices.storage G v).
 pose(rest:=PriorOccurrence.widen _ _ _ _ _ _ _ (and_right _ _ _ child) (transitive _ _ _ _ inc bill)).
 pose(joined:=MiddleStep.transitivity G(p 0)(p 1)(p 2)(p 3)(p 4)(p 5)(p 6)(pay v)
   (a 0)(a 6)(a 5)U (CutPacket.original _ _ _ data)(CutPacket.models _ _ _ data)
   (CutPacket.fee _ _ _ data)six_fee(transitive _ _ _ _ raised bill)middle back rest).
 exact(and_intro _ _ _ (and_left _ _ _ child)(PriorOccurrence.widen _ _ _ _ _ _ _ joined(fits G z))).
Qed.

Theorem physical G p (regs:nat->term) H Wt Rt n k u x y ut lt rt er el er' w tag other U
 (a:=CutPacket.arguments n k u (regs 4)(regs 5)x y ut lt rt er el er')
 (e:=Raising.sites_of p) (z:=p 7)
 (data:CutPacket.inputs G p a)(six_fee:derives G(Le(Midpoint.fee(p 0))(p 5)))
 (middle:derives G(row(p 0)(p 1)Scope[a 0;a 5]))
 (tagger:derives G(SubjectTags.model(Storage.ceiling(p 0))H))
 (tree:derives G(row(p 0)(p 1)Tree[SubjectTags.node conv regs;tj(regs 1)(regs 2)(regs 3)(regs 5)]))
 (stored:RuleStorage.previous G(p 0)H conv regs)
 (tag_action:derives G(row Wt Rt Substitute[a 1;w;regs 9;tag]))
 (edge:derives G(StagePacket.packet e z(Succ(a 0))(a 3)(a 4)))
 (child:derives G(And(Eq tag other)(StagePacket.packet e z(a 0)(a 5)U))) :
 (RuleStorage.ready G(p 0)H(SubjectTags.node conv regs)(SubjectTags.data conv regs)(SubjectTags.marks conv regs) *
  derives G(And(row Wt Rt Substitute[a 1;w;SubjectTags.data conv regs;tag])
   (And(Eq tag other)(StagePacket.packet e(it 16384 z)(a 0)(a 6)U))))%type.
Proof.
 split;[exact(RuleStorage.seal G(p 0)H conv regs tagger(Payment.within _ _ _ _ _ 0 tree)stored)|].
 exact(and_intro _ _ _ tag_action(left G p a tag other U data six_fee middle edge child)).
Qed.
Print Assumptions physical.
