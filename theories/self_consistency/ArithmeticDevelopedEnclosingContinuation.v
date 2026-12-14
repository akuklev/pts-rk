(** Continue a settled enclosing return across the actual kept application.
    The payer and endpoint are chosen by the sibling theorem. A single cap
    determined by the source pays the whole application in the next checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTermTowerBounds
 ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticTypedSourceTransfer ArithmeticSourceStageSelection
 ArithmeticFusedFixedStandardRead ArithmeticFusedCalleeReceipt ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedReturnGradeInduction
 ArithmeticDevelopedEnclosingSibling ArithmeticDevelopedEnclosingReplay ArithmeticDevelopedEnclosingPayment ArithmeticDevelopedSignedEnclosingReturn
 ArithmeticLiftedPassAgreementEffects ArithmeticWorkerBodyParallelProgram ArithmeticTypedSourcePackets ArithmeticFactTransport
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticFusedZeroSelection ArithmeticAdditionOrder ArithmeticStandardBetaBounds.
Module ArithmeticDevelopedEnclosingContinuation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation fee:=ArithmeticFusedFixedStandardRead.receipt.
Local Abbreviation paid:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation budget:=ArithmeticDevelopedEnclosingReplay.budget.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation kept:=(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead).
Local Abbreviation place:=ArithmeticDevelopedSignedEnclosingReturn.placement.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition price K cap:=And(Le(it 2202 cap)(syntax_bound K))(Le(it 2202 cap)(normal_bound K)).
Lemma price_ren K cap f:rename_formula f(price K cap)=price(rename_parameters f K)(rn f cap).
Proof. apply ArithmeticDevelopedEnclosingReplay.price_ren. Qed.
Lemma budget_ren n w A b z l e s y f:rn f(budget n w A b z l e s y)=
 budget(rn f n)(rn f w)(rn f A)(rn f b)(rn f z)(rn f l)(rn f e)(rn f s)(rn f y).
Proof. unfold budget,ArithmeticFusedZeroSelection.sum;cbn[fold_right rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Lemma fit G n w A b z l e s y B (small:derives G(Le s B))(end0:derives G(Le y B)):
 derives G(Le(budget n w A b z l e s y)(budget n w A b z l e B B)).
Proof.
 unfold budget,ArithmeticFusedZeroSelection.sum;cbn[fold_right].
 do 4(apply ArithmeticAdditionOrder.monotone;[apply reflexive|]).
 apply ArithmeticAdditionOrder.monotone;[apply ArithmeticStandardBetaBounds.binary_monotone;[apply reflexive|exact small]|].
 apply ArithmeticAdditionOrder.monotone;[exact end0|apply reflexive].
Qed.
Local Lemma widen G K v w n t y (le:derives G(Le v w))(rd:derives G(fee K v n t y)):derives G(fee K w n t y).
Proof.
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge G K v n t y _ rd);intros J f d more by0 seen.
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren.
 unfold fee;eapply(ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>d));[intros;eapply transitive;[exact by0|exact(more _ le)]|].
 rewrite ArithmeticTypedSourcePackets.read_subst,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact seen.
Qed.

(** Neither the result y nor the size of its payer Q occurs in B. The
    actual two child reads can come from independent tables. *)
Theorem at_booked G F M Q K n phys child whole endpoint A b z l e s y B
 (cap:=budget n whole A b z l e B B)(mf:derives G(conditions F))(mm:derives G(conditions M))
 (mq:derives G(conditions Q))(mk:derives G(conditions K))(cash:derives G(price K cap))
 (left:derives G(fee F l n phys endpoint))(head:derives G(Eq endpoint(lam A b)))
 (right:derives G(read M n child e z))(stored:derives G(Eq(app phys child)whole))
 (sub:derives G(paid Q s n z b y))(small:derives G(Le s B))(last:derives G(Le y B)):
 derives G(fee K(it 2202 cap)n whole y).
Proof.
 pose(v:=budget n whole A b z l e s y).
 pose(le:=ArithmeticTermTowerBounds.monotone 2202 G v cap(fit _ _ _ _ _ _ _ _ _ _ _ small last)).
 assert(room:derives G(price K v))by(apply and_intro;eapply transitive;[exact le|exact(and_left _ _ _ cash)|exact le|exact(and_right _ _ _ cash)]).
 eapply widen;[exact le|].
 eapply(ArithmeticDevelopedSignedEnclosingReturn.open_charge G F l n phys endpoint _ left);intros J f d more by0 seen.
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename;unfold v;rewrite budget_ren.
 pose proof(more _ head)as eh;cbn[rename_formula]in eh;rewrite ArithmeticBinaryConstructors.binary_rename in eh.
 pose proof(more _ stored)as ew;cbn[rename_formula]in ew;rewrite ArithmeticBinaryConstructors.binary_rename in ew.
 assert(rf:derives J(read(rename_parameters f F)(rn f n)(rn f phys)d(lam(rn f A)(rn f b))))by(eapply ArithmeticFactTransport.transport;[|exact seen];eqs).
 eapply(ArithmeticDevelopedEnclosingReplay.at_booked J(rename_parameters f F)(rename_parameters f M)(rename_parameters f Q)(rename_parameters f K)
  (rn f n)(rn f phys)d(rn f A)(rn f b)(rn f child)(rn f e)(rn f z)(rn f l)(rn f s)(rn f y)(rn f whole)).
 - lift more mf conditions_rename.
 - lift more mm conditions_rename.
 - lift more mq conditions_rename.
 - lift more mk conditions_rename.
 - exact rf.
 - lift more right ArithmeticTypedSourcePackets.read_rename.
 - exact by0.
 - exact ew.
 - lift more sub ArithmeticFusedCalleeReceipt.priced_ren.
 - pose proof(more _ room)as cash1;rewrite price_ren in cash1;unfold v in cash1;rewrite budget_ren in cash1;exact cash1.
Qed.

Theorem at_kept G X A R O P N F K q v n D fn x z C T r o a0 b0 i0 j0 g0 raw0 h0 endpoint ann body
 child mark phys mark1 whole mark2 l Z
 (M:=obs X)(bill:=ArithmeticDevelopedEnclosingSibling.seed O n z body(o 1))(B:=it 256 bill)(cap:=budget n whole ann body z l(o 8)B B)
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mp:derives G(conditions P))(mf:derives G(conditions F))(mk:derives G(conditions K))
 (ao:derives G(inc A O))(ro:derives G(inc R O))(so:derives G(inc M O))(op:derives G(inc O P))
 (room:derives G(ArithmeticDevelopedEnclosingSibling.room P bill))(cash:derives G(price K cap))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret A R n D x C r a0 b0 i0 j0 g0 raw0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))(frame:place G q kept v n child mark z(o 12)phys mark1 whole mark2)
 (read0:derives G(fee F l n phys endpoint))(route:ArithmeticDevelopedEnclosingSibling.method G z body(o 3))
 (ih:derives G(ArithmeticFusedReturnGradeInduction.prior P N(o 9)))
 (go:forall J f raw h y,mv G J f->derives J(fee(rename_parameters f K)(it 2202(rn f cap))(rn f n)(rn f whole)y)->
 derives J(ret(rename_parameters f P)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)
 (rn f ann)(rn f body)(rn f(o 3))(rn f(o 5))(rn f(o 9))raw h y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(right:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D(app fn x)z T o(v 8)(v 10)mm outer valid
 (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ frame)).
 pose(fe:=ArithmeticDevelopedSignedEnclosingReturn.same_function _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 pose(pe:=ArithmeticDevelopedSignedEnclosingReturn.parent_value _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 assert(stored:derives G(Eq(app phys(v 8))whole))by(eapply transitivity;[apply ArithmeticBinaryConstructors.binary_equal;[exact fe|apply eq_reflexivity]|exact pe]).
 eapply(ArithmeticDevelopedEnclosingSibling.at_parent G X A R O P N n D fn x z C T r o a0 b0 i0 j0 g0 raw0 h0 endpoint ann body Z
  mm mo mp ao ro so op room inner outer prev head route ih).
 intros J f Q y raw h more mq limits by0 sub settled.
 eapply(go J f raw h y more);[|exact settled].
 pose proof(more _ head)as shape;cbn[rename_formula]in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 pose proof(more _ stored)as ew;cbn[rename_formula]in ew;rewrite ArithmeticBinaryConstructors.binary_rename in ew.
 pose proof(and_right _ _ _ limits)as small;change(derives J(Le(normal_bound Q)(it 256(rn f bill))))in small.
 assert(bq:derives J(Le(normal_bound Q)(rn f B)))by(unfold B;rewrite ArithmeticTermTowerBounds.iterate_rename;exact small).
 unfold cap;rewrite budget_ren.
 eapply(at_booked J(rename_parameters f F)(rename_parameters f M)Q(rename_parameters f K)(rn f n)(rn f phys)(rn f(v 8))(rn f whole)
  (rn f endpoint)(rn f ann)(rn f body)(rn f z)(rn f l)(rn f(o 8))(normal_bound Q)y(rn f B)).
 - lift more mf conditions_rename.
 - lift more mm conditions_rename.
 - exact mq.
 - lift more mk conditions_rename.
 - pose proof(more _ cash)as got;rewrite price_ren in got;unfold cap in got;rewrite budget_ren in got;exact got.
 - lift more read0 ArithmeticFusedFixedStandardRead.receipt_ren.
 - exact shape.
 - lift more right ArithmeticTypedSourcePackets.read_rename.
 - exact ew.
 - exact sub.
 - exact bq.
 - exact(transitive _ _ _ _ by0 bq).
Qed.
End ArithmeticDevelopedEnclosingContinuation.
Print Assumptions ArithmeticDevelopedEnclosingContinuation.at_booked.
Print Assumptions ArithmeticDevelopedEnclosingContinuation.at_kept.
