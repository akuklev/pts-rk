(** Classifier selection for ax_pi or ax_sort at any physical formation
    of the displayed sort, including a chain of original conversions. *)
From ManuscriptSourceSix Require Import FormationJoin ProductComparison.
From ManuscriptArithmeticElaboration Require SortOccurrence.
From ManuscriptArithmeticDecoration Require Import TagPackets Storage SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From AgreementIntegration Require AgreementProjectedRows.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticFactTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation U:=(unary StructuralCodes.TSort).
Theorem tag_at_sort G Q R H d C v k cf A h g
 (raw:derives G(model Q R(Succ Q)))(tags:derives G(SubjectTags.model(ceiling Q)H))
 (chosen:derives G(PhysicalConversion.formed Q R H d C(U v)k cf A h g)):
 derives G(TaggerFunction.same A h(U v)SubjectTags.zero_sort).
Proof.
 pose(canonical:=SortOccurrence.from_tree _ _ _ _ _ _ _ _ _ raw tags(and_left _ _ _ chosen)).
 eapply TaggerFunction.unique;[exact tags|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ chosen)))|
 exact(and_left _ _ _(and_left _ _ _ canonical))].
Qed.

Theorem from_index G e V H L K n D E c s h proof d C v k cf A ah g
 (raw:derives G(model(e 0)(e 1)(Succ(e 0))))(tags:derives G(SubjectTags.model(ceiling(e 0))(e 2)))
 (chosen:derives G(PhysicalConversion.formed(e 0)(e 1)(e 2)d C(U v)k cf A ah g))
 (code:derives G(Eq k(nc 0)))
 (cap:derives G(SourceCapPacket.packet e n c))
 (written:derives G(And(TagPackets.ready_formula(e 0)(e 2)c s h)(CertificateLabels.paired L K V H n D E proof s h(U v)Zero))):
 derives G(TypingGoal.payload e V H L K n D E c A g).
Proof.
 pose(tag:=tag_at_sort _ _ _ _ _ _ _ _ _ _ _ _ raw tags chosen).
 pose(num:=two_equal _ _ _ _ _ _ _ _ code(eq_reflexivity _ _)(and_left _ _ _(and_right _ _ _ chosen))).
 assert(grade:derives G(Eq g Zero)).
 { eapply or_elim;[exact(ArithmeticNaturalFunctionality.natural_view _ _ _ _ _ _ raw num)|eapply and_right,here|].
   apply false_elim;eapply ArithmeticNaturalFunctionality.positive_zero;[apply under;exact raw|apply here]. }
 eapply FormationJoin.from_packet;[exact tags|exact cap|].
 apply and_intro;[exact(and_left _ _ _ written)|].
 pose(pair:=and_right _ _ _ written). apply and_intro;[|exact(and_right _ _ _ pair)].
 eapply(ArithmeticFactTransport.transport G H (Succ V) Rule [n;D;E;proof;s;U v;Zero] [n;D;E;proof;s;A;g]);
 [repeat split;first[apply eq_reflexivity|exact(symmetry _ _ _(and_left _ _ _ tag))|exact(symmetry _ _ _ grade)|exact tt]|
 exact(and_left _ _ _ pair)].
Qed.
Theorem from_formation G e p V H L K n D E c s h proof d C v k cf A ah g
 (raw:derives G(model(e 0)(e 1)(Succ(e 0))))(tags:derives G(SubjectTags.model(ceiling(e 0))(e 2)))
 (chosen:derives G(PhysicalConversion.formed(e 0)(e 1)(e 2)d C(U v)k cf A ah g))
 (room:AgreementProjectedRows.supply G p)
 (conversion:derives G(ProductComparison.equation(p 0)(p 1)n k(nc 0)))
 (cap:derives G(SourceCapPacket.packet e n c))
 (written:derives G(And(TagPackets.ready_formula(e 0)(e 2)c s h)(CertificateLabels.paired L K V H n D E proof s h(U v)Zero))):
 derives G(TypingGoal.payload e V H L K n D E c A g).
Proof.
 eapply from_index;[exact raw|exact tags|exact chosen|exact(ProductComparison.read _ _ _ _ _ room conversion)|exact cap|exact written].
Qed.
Print Assumptions from_index.
Print Assumptions tag_at_sort.
Print Assumptions from_formation.
