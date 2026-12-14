(** Price one old conversion around an already selected substituted child.
    Generate its target classifier from the old body and operand judgments. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors.
From ManuscriptBodyConversionCommon Require Donor Return.
From ManuscriptPricedBodyConversion Require Same Physical AtCut.
From ManuscriptPricedReturn Require Shell.
From ManuscriptReachSetup Require Models.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptReachRaw Require Endpoint.
From ManuscriptOperandWeakening Require Result.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticTyping Require TypingProgram.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation paired:=CertificateLabels.paired.
Local Abbreviation ext:=TypingProgram.extend.
Definition use:=Return.use.

Theorem from_cuts G W R V H L K CW CR CV CH CL CK WY RY n D E domain i A B k ep b g qu u c s marks T Y ch h Z
 (old:Models.models G W R V H L K)(selected:Models.models G CW CR CV CH CL CK)
 (parent:derives G(Donor.outer V H n D E domain i A B k ep b g))
 (operand:derives G(GradeInduction.typed V H n D E qu u domain i))
 (child:derives G(paired CL CK CV CH n D E c s marks T g))
 (left:derives G(Same.cut CW CR u A T))(origY:derives G(model WY RY(Succ WY)))(right:derives G(Same.cut WY RY u B Y))
 (up:le G u(Q h))(key_price:le G(Shell.key A B k ep)(Q h))(cp:le G c(Q ch))
 (go:use G n D E c s marks T B u g ch h Z):derives G Z.
Proof.
 eapply(Donor.with_rows G W R V H CW CR WY RY n D E domain i A B k ep b g qu u T Y _
  (Models.raw old)(Models.six old)parent operand(Models.raw selected)left origY right).
 intros J f m U P S w raw six body code cutT cutY.
 pose proof(m _ child)as out;rewrite Result.pair_ren in out.
 pose proof(m _ key_price)as fee;cbn [rename_formula]in fee;rewrite Shell.key_ren in fee.
 eapply(ManuscriptPricedBodyConversion.Physical.construct J U P U S _ _ _ _ _ _ (rn f n)(rn f D)(rn f E)
  (rn f domain)(rn f i)(rn f A)(rn f B)(rn f k)(rn f ep)(rn f b)(rn f g)(rn f c)(rn f s)(rn f marks)
  (rn f u)w(rn f T)(rn f Y)(rn f ch)(rn f h)_ raw six body
  (Models.move _ _ _ _ _ _ _ _ _ m selected)out code cutT cutY(m _ up)fee(m _ cp)).
 apply(Return.consume J U P _ _ _ _ _ _ _ _ (rn f B)(rn f u)_ _ _ _ raw cutY).
 exact(Return.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m go).
Qed.

Theorem from_pairs G W R V H L K CW CR CV CH CL CK n D E domain i A B k ep b hb g qu u hu c s marks T ch h Z
 (old:Models.models G W R V H L K)(selected:Models.models G CW CR CV CH CL CK)
 (parent:derives G(paired L K V H(Succ n)(ext D domain)(ext E i)(Shell.key A B k ep)b hb B g))
 (operand:derives G(paired L K V H n D E qu u hu domain i))
 (child:derives G(paired CL CK CV CH n D E c s marks T g))
 (left:derives G(Same.cut CW CR u A T))
 (up:le G u(Q h))(key_price:le G(Shell.key A B k ep)(Q h))(cp:le G c(Q ch))
 (go:use G n D E c s marks T B u g ch h Z):derives G Z.
Proof.
 eapply(Endpoint.from_pairs G V H W R L K n D E domain i(Shell.key A B k ep)b hb B g qu u hu _
  (Models.raw old)(Models.six old)(Models.labels old)parent operand).
 intros J f m P full label Y ry cuts.
 pose proof(m _ (and_left _ _ _ parent))as par.
 change(derives J(rename_formula f(Donor.outer V H n D E domain i A B k ep b g)))in par.
 rewrite Donor.outer_ren in par.
 pose proof(m _ operand)as arg;rewrite Result.pair_ren in arg.
 pose proof(m _ child)as out;rewrite Result.pair_ren in out.
 pose proof(m _ left)as cut;rewrite Donor.cut_ren in cut.
 pose proof(m _ key_price)as fee;cbn [rename_formula]in fee;rewrite Shell.key_ren in fee.
 exact(from_cuts J _ _ _ _ _ _ _ _ _ _ _ _ _ P (rn f n)(rn f D)(rn f E)(rn f domain)(rn f i)(rn f A)(rn f B)
  (rn f k)(rn f ep)(rn f b)(rn f g)(rn f qu)(rn f u)(rn f c)(rn f s)(rn f marks)(rn f T)Y(rn f ch)(rn f h)_
  (Models.move _ _ _ _ _ _ _ _ _ m old)(Models.move _ _ _ _ _ _ _ _ _ m selected)
  par(and_left _ _ _ arg)out cut ry(and_right _ _ _(and_right _ _ _ cuts))(m _ up)fee(m _ cp)
  (Return.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m go)).
Qed.
Print Assumptions from_pairs.
