(** Conversion on either side of a physical weakening comparison. The source
    equality changes context with the subject. A target equality is already
    at the extended depth. The original tagger retains the typing child's tag. *)
From Stdlib Require Import List Lia.
From ManuscriptAssignmentWeakening Require RaisePacket.
From ManuscriptSourceAssignments Require Raising.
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
Local Abbreviation packet := StagePacket.packet.

Lemma fits G z : derives G(Le(pay(pay(it 1416 z)))(it 16384 z)).
Proof. unfold SmallReceiver.budget;rewrite <-!ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia). Qed.

Theorem left G p n k A B x y U (e:=Raising.sites_of p)(z:=p 7)
 (data:RaisePacket.inputs G p)(kn:derives G(Le k n))
 (sa:derives G(row(p 0)(p 1)Scope[n;A]))(sb:derives G(row(p 0)(p 1)Scope[n;B]))
 (sx:derives G(row(p 0)(p 1)Scope[Succ n;x]))
 (ax:derives G(row(p 0)(p 1)Shift[k;A;x]))(by':derives G(row(p 0)(p 1)Shift[k;B;y]))
 (edge:derives G(packet e z n A B))(child:derives G(packet e z(Succ n)x U)):
 derives G(packet e(it 16384 z)(Succ n)y U).
Proof.
 pose(v:=it 1416 z). pose(inc:=ArithmeticTermTowerBounds.increasing 1416 G z).
 pose(wide:=transitive _ _ _ _ (RaisePacket.site_six _ _ data)inc).
 pose(raised:=RaisePacket.from_rows G p n k A x B y data kn sa sb ax by' edge).
 pose(back:=StructuralSteps.reverse G e v (Succ n)x y wide raised).
 pose(bill:=ArithmeticTermTowerBounds.increasing StagePrices.storage G v).
 pose(rest:=PriorOccurrence.widen _ _ _ _ _ _ _ child(transitive _ _ _ _ inc bill)).
 pose(joined:=MiddleStep.transitivity G(p 0)(p 1)(p 2)(p 3)(p 4)(p 5)(p 6)(pay v)
   (Succ n)y x U (RaisePacket.original _ _ data)(RaisePacket.tables _ _ data)
   (RaisePacket.choose_raw _ _ data)(RaisePacket.choose_six _ _ data)(transitive _ _ _ _ wide bill)sx back rest).
 exact(PriorOccurrence.widen _ _ _ _ _ _ _ joined(fits G z)).
Qed.

Theorem right G p n x A B (e:=Raising.sites_of p)(z:=p 7)
 (data:RaisePacket.inputs G p)(sa:derives G(row(p 0)(p 1)Scope[Succ n;A]))
 (child:derives G(packet e z(Succ n)x A))(edge:derives G(packet e z(Succ n)A B)):
 derives G(packet e(it 16384 z)(Succ n)x B).
Proof.
 pose(joined:=MiddleStep.transitivity G(p 0)(p 1)(p 2)(p 3)(p 4)(p 5)(p 6)z
   (Succ n)x A B(RaisePacket.original _ _ data)(RaisePacket.tables _ _ data)
   (RaisePacket.choose_raw _ _ data)(RaisePacket.choose_six _ _ data)(RaisePacket.site_six _ _ data)sa child edge).
 eapply PriorOccurrence.widen;[exact joined|].
 unfold SmallReceiver.budget; apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia).
Qed.

Theorem physical_left G p (a:nat->term) H Wt Rt n k x y peer U
 (e:=Raising.sites_of p)(z:=p 7)(data:RaisePacket.inputs G p)(kn:derives G(Le k n))
 (tagger:derives G(SubjectTags.model(Storage.ceiling(p 0))H))
 (tree:derives G(row(p 0)(p 1)Tree[SubjectTags.node conv a;tj(a 1)(a 2)(a 3)(a 5)]))
 (prev:RuleStorage.previous G(p 0)H conv a)
 (sa:derives G(row(p 0)(p 1)Scope[n;a 4]))(sb:derives G(row(p 0)(p 1)Scope[n;a 5]))
 (sx:derives G(row(p 0)(p 1)Scope[Succ n;x]))
 (ax:derives G(row(p 0)(p 1)Shift[k;a 4;x]))(by':derives G(row(p 0)(p 1)Shift[k;a 5;y]))
 (edge:derives G(packet e z n(a 4)(a 5)))
 (child:derives G(And(row Wt Rt Shift[k;a 9;peer])(packet e z(Succ n)x U))):
 (RuleStorage.ready G(p 0)H(SubjectTags.node conv a)(SubjectTags.data conv a)(SubjectTags.marks conv a) *
  derives G(And(row Wt Rt Shift[k;SubjectTags.data conv a;peer])(packet e(it 16384 z)(Succ n)y U)))%type.
Proof.
 split;[exact(RuleStorage.seal _ _ _ _ _ tagger(Payment.within _ _ _ _ _ 0 tree)prev)|].
 exact(and_intro _ _ _(and_left _ _ _ child)(left G p n k _ _ _ _ _ data kn sa sb sx ax by' edge(and_right _ _ _ child))).
Qed.
Print Assumptions physical_left.
Print Assumptions right.
