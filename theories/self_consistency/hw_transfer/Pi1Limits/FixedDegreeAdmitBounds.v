From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAffineIterationEnvelope ArithmeticPolynomialTermEnvelope
 ArithmeticCallSyntax ArithmeticRawSubstitutionModelSyntax.
From Pi1Limits Require Export FixedDegreeAdmitSpecialize.
Local Abbreviation st:=subst_term.
Local Opaque stages toll FixedDegreeAdmitSpecialize.height.
Lemma values_sub p f:st f(FixedDegreeAdmit.base p)=FixedDegreeAdmit.base p.
Proof.
 unfold FixedDegreeAdmit.base,padded;cbn [subst_term];rewrite !sum_sub.
 unfold FixedDegreeAdmitGrowth.static,FixedDegreeAdmit.initials,FixedDegreeAdmitSeed.origin;cbn [map RoundLogic.fields nth].
 rewrite !stationary_wire,!label_sub,!cert_sub;unfold nc;rewrite !lit_sub;reflexivity.
Qed.
Lemma digits_sub p N f:st f(FixedDegreeAdmit.digits p N)=FixedDegreeAdmit.digits p(st f N).
Proof. unfold FixedDegreeAdmit.digits,FixedDegreeEmitGrowth.size,logsize;cbn [subst_term];rewrite ArithmeticAffineIterationEnvelope.value_subst,values_sub.
 unfold rate,ArithmeticPolynomialTermEnvelope.affine_rate;rewrite !ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma room_sub p pad N f:st f(FixedDegreeAdmit.room p pad N)=FixedDegreeAdmit.room p pad(st f N).
Proof. unfold FixedDegreeAdmit.room,FixedDegreeAdmitLoop.ceiling;cbn [subst_term];rewrite ArithmeticTermTowerBounds.iterate_subst,digits_sub,ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Definition joint_room p pad G N:=FixedDegreeEmitElementary.bound G (FixedDegreeAdmit.room p pad) N (room_sub p pad).
Section Operator.
Context(p:FixedDegreeAdmitStock.stock)(g:nat)(B:expr 2)(F:expr 0)
 (j:judgment empty F(classifier p g B)(ScopedEvaluation.rank 3(ScopedEvaluation.rank 12 g))).
Definition price:=FixedDegreeAdmitSpecialize.room p g B F j.
Lemma natural N f:st f(price N)=price(st f N).
Proof. unfold price,FixedDegreeAdmitSpecialize.room;cbn [subst_term];rewrite room_sub.
 unfold FixedDegreeAdmitSpecialize.fee,FixedDegreeAdmitSpecialize.bound,FixedDegreeAdmitSpecialize.scale,mid;
 cbn [subst_term];rewrite !cancel_sub,ArithmeticTermTowerBounds.iterate_subst;cbn [subst_term];rewrite ?cancel_sub;cbn [subst_term];
 rewrite !image_sub,!digits_sub;reflexivity. Qed.
Definition specialization_room G N:=FixedDegreeEmitElementary.bound G price N natural.
End Operator.
Print Assumptions joint_room.
Print Assumptions specialization_room.
