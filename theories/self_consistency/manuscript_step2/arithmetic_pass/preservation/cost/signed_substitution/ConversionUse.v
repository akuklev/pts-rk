(** The changed signed proof from Answer.take pays the fourth physical
    field of the new conversion. The second conjunct includes its label row. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptPassCertificateCost Require Growth Conversion.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptSignedSubstitution Require Answer.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Theorem install G e LV LH n D E A B p d C F q r s h g x y
 (bank:derives G(Frame.setup e))(labels:derives G(CertificateLabels.model LV LH))
 (room:derives G(Le(it 256(e 8))(e 10)))(label_room:derives G(Le(it 256(e 8))LV))
 (payload:derives G(Le(e 14)(e 8)))(old:derives G(Le(Conversion.cert A B p d)(e 8)))
 (fields:Conversion.data G(e 14)[n;D;E;C;F;s;h;g;x;y])
 (paid_child:derives G(Storage.paid(Add(e 14)p)q))
 (child:derives G(CertificateLabels.paired LV LH(e 10)(e 11)n D E q s h C g))
 (left:derives G(fact(e 11)(Succ(e 10))Code[n;C;x]))
 (right:derives G(fact(e 11)(Succ(e 10))Code[n;F;y]))
 (signed:derives G(Answer.written e true n r x y))(trace:derives G(Answer.trace e d r)):
 derives G(And(Storage.paid(Add(e 14)(Conversion.cert A B p d))(Conversion.cert C F q r))
 (CertificateLabels.paired LV LH(e 10)(e 11)n D E(Conversion.cert C F q r)s h F g)).
Proof.
 pose(price:=Growth.accepted G(e 12)(e 13)(e 14)(e 15)d r(e 14)
   (Frame.get _ _ Frame.traces bank)trace(reflexive _ _)(Storage.raw _ _ _ (Frame.get _ _ Frame.operand_room bank))).
 exact(Conversion.write G(e 8)(e 9)(e 10)(e 11)LV LH(e 14)n D E A B p d C F q r s h g x y
  (Frame.get _ _ Frame.six bank)labels room label_room payload old fields paid_child price child left right signed).
Qed.
Print Assumptions install.
