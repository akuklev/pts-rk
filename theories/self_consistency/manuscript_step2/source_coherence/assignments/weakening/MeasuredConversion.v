(** Use the actual second proof of an original conversion at its certified
    height. The chosen comparison digit pays for shifting its equality. *)
From Stdlib Require Import List.
From ManuscriptAssignmentWeakening Require Conversion RaisePacket.
From ManuscriptGeneratedComparison Require PhysicalRead EqualityCredit CommonSlot SetupQuery ConversionStep.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormationHeight Require Depth.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptSourceAssignments Require Raising.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage Storage.
From ManuscriptUntaggedEquality Require StagePacket Occurrence OccurrenceRows SourceDigit.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticSourcePremiseInduction ArithmeticWorkerBodyEnvironment
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticTreeCodes ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation conv := SubjectTags.conversion_case.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Definition frame(e:nat->term) z (i:nat):=match i with 7=>z|_=>e i end.
Definition registers (a:nat->term) t v tag mark i:=nth i
 [tj(a 0)(a 1)(a 4)(a 6);a 0;a 1;a 4;a 5;a 6;a 7;t;v;tag;mark]Zero.

Lemma inputs G e tags r z (q:=SetupQuery.query e tags)
 (service:derives G(Resources.data e))(inside:derives G(Le(CommonSlot.start q r)(e 11)))
 (mark:derives G(CommonSlot.mark q r z)):RaisePacket.inputs G(frame e z).
Proof.
 pose(fixed:=Resources.fixed _ _ service). pose(room:=and_right _ _ _(and_right _ _ _ fixed)).
 assert(order:derives G(Le(Occurrence.position e Zero)(CommonSlot.start q r))).
 { eapply transitive;[apply SourceDigit.monotone,ArithmeticSuccessorDeductions.successor_monotone,zero|].
   apply ArithmeticAdditionCancellation.extend_right. }
 pose(first:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _
   (Resources.tower _ _ service)order inside(and_left _ _ _(and_right _ _ _ fixed))mark).
 constructor;[exact(Resources.original _ _ service)|exact(and_left _ _ _(and_left _ _ _ fixed))|
 exact(and_left _ _ _ room)|exact(and_left _ _ _(and_right _ _ _ room))|
 exact(transitive _ _ _ _(and_left _ _ _(and_right _ _ _(and_right _ _ _ room)))first)|
 exact(transitive _ _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ room))))first)].
Qed.

Theorem left G e tags a t v xtag labels peer U Wt Rt h r z k x y
 (q:=SetupQuery.query e tags)(p:=frame e z)(b:=registers a t v xtag labels)
 (service:derives G(Resources.data e))(slot:derives G(Le(CommonSlot.start q r)(e 11)))
 (mark:derives G(CommonSlot.mark q r z))(fits:derives G(Le h r))
 (depth:derives G(Depth.tree(e 18)(e 19)(ConversionStep.code a t v)h))
 (tree:derives G(row(e 0)(e 1)Tree[ConversionStep.code a t v;tj(a 0)(a 1)(a 4)(a 6)]))
 (guards:derives G(FormationSites.premises(e 0)(e 1)ArithmeticCheckerRules.rule_conversion a))
 (equality:derives G(ArithmeticSourcePremiseInduction.source e v(ej(a 0)(a 1)(a 5)(a 6)(unary TSort(a 7)))))
 (tagger:derives G(SubjectTags.model(Storage.ceiling(e 0))tags))(prev:RuleStorage.previous G(e 0)tags conv b)
 (kn:derives G(Le k(a 2)))
 (sa:derives G(row(e 0)(e 1)Scope[a 2;a 5]))(sb:derives G(row(e 0)(e 1)Scope[a 2;a 6]))
 (sx:derives G(row(e 0)(e 1)Scope[Succ(a 2);x]))
 (ax:derives G(row(e 0)(e 1)Shift[k;a 5;x]))(sy:derives G(row(e 0)(e 1)Shift[k;a 6;y]))
 (child:derives G(And(row Wt Rt Shift[k;xtag;peer])(OccurrenceRows.packet e z(Succ(a 2))x U))):
 (RuleStorage.ready G(e 0)tags(ConversionStep.code a t v)xtag labels *
  derives G(And(row Wt Rt Shift[k;xtag;peer])(OccurrenceRows.packet e(it 16384 z)(Succ(a 2))y U)))%type.
Proof.
 pose(below:=PhysicalRead.physical_child G _ _ _ _ [t;v] 1 v h eq_refl(Resources.depth _ _ service)depth).
 pose(edge:=EqualityCredit.from_child G e tags v h (a 0)(a 1)(a 5)(a 6)(unary TSort(a 7))(a 2)r z service equality below fits
   (ManuscriptGeneratedComparison.Conversion.number _ _ _ guards)slot mark).
 exact(Conversion.physical_left G p b tags Wt Rt (a 2)k x y peer U(inputs _ _ _ _ _ service slot mark)kn tagger tree prev sa sb sx ax sy edge child).
Qed.
Print Assumptions inputs.
Print Assumptions left.
