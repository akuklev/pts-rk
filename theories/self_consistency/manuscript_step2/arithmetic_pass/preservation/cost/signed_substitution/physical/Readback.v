(** Consume the transformed witness on the same physical output wires.
    The signed row and its price always refer to the same proof. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallSyntax.
From AgreementIntegration Require AgreementApplicationBudget.
From ManuscriptPassSignedCut Require PaidStep.
From ManuscriptPassSignedWalk Require Install.
From ManuscriptSignedSubstitution Require Receipt Window.
From ManuscriptPassCertificateCost Require Conversion.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptPhysicalSigned Require Processed PassPrice WalkRoom.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition charge v:=WalkRoom.charge(PassPrice.local_base v).
Definition credit v:=Install.credit(charge v).
Theorem receipt G v K n d x y (key:derives G(Le d(charge v)))
 (row:derives G(PaidStep.ticket Tree(PassPrice.six_out v)K(charge v)d n x y)):
 derives G(Receipt.packet true(PassPrice.raw_out v)(credit v)(PassPrice.six_out v)K n d x y).
Proof.
 pose(bound:=WalkRoom.proof_price G(PassPrice.local_base v)d key).
 eapply(PaidStep.read _ _ _ _ _ _ _ _ _ _ row);intros J f p mv paid real.
 rewrite Receipt.packet_ren. eapply Receipt.put;[|exact real|unfold credit;rewrite Install.credit_ren;exact paid].
 pose proof(mv _ bound)as price;cbn[rename_formula]in price;rewrite PaidStep.cap_ren in price.
 exact(transitive _ _ _ _(AgreementApplicationBudget.bound _ _ _ _ paid)price).
Qed.
Theorem write G v R K L H n D E s h g A T p d C F q x y
 (six:derives G(TypingProgram.model(PassPrice.six_out v)R(Succ(PassPrice.raw_out v))K))
 (labels:derives G(CertificateLabels.model L H))(marks:derives G(Le(PassPrice.six_out v)L))
 (old:derives G(Le(Conversion.cert A T p d)(it 1312 v)))
 (fields:Conversion.data G(credit v)[n;D;E;C;F;s;h;g;x;y])
 (paid:derives G(Storage.paid(Add(credit v)p)q))
 (child:derives G(CertificateLabels.paired L H(PassPrice.six_out v)K n D E q s h C g))
 (left:derives G(erases(PassPrice.six_out v)K n C x))(right:derives G(erases(PassPrice.six_out v)K n F y))
 (signed:derives G(PaidStep.ticket Tree(PassPrice.six_out v)K(charge v)d n x y)):
 derives G(Install.result L H(PassPrice.six_out v)K n D E s h F g(Add(credit v)(Conversion.cert A T p d))).
Proof.
 eapply Install.write;[exact six|exact labels|apply reflexive|exact marks| | |exact fields|exact paid|exact child|exact left|exact right|exact signed].
 - pose proof(Window.expression G(Install.credit(Var 0))(fun _=>charge v)(charge v)42(fun _=>reflexive _ _)ltac:(vm_compute;lia))as size.
   unfold Install.credit in size;cbn[subst_term]in size;rewrite ArithmeticCallSyntax.numeral_subst in size;exact size.
 - exact(transitive _ _ _ _ old(ArithmeticTermTowerBounds.height_monotone 1312 1771 ltac:(lia) G v)).
Qed.
Print Assumptions receipt.
Print Assumptions write.
