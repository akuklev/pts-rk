(** Install the signed cut equation on the selected recursive typing and
    label witness, at its own depth, context, subject, marks, and grade. *)
From ManuscriptPricedBodyConversion Require Cost Same.
From ManuscriptPricedJoin Require Family.
From ManuscriptPricedReturn Require Shell.
From ManuscriptPricedCuts Require Cut.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptHitCommon Require Receiver Finish Edge.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result Conversion.
From ManuscriptReachSetup Require Models.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptSourceSix Require Import SignedRows.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation Q := Double.ceiling.
Local Abbreviation le G x y := (derives G(Le x y)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation paired := CertificateLabels.paired.

Definition consume G n D E c s marks T Y grade ch h Z := forall J f,moves G J f->forall U P H L p,
 let q:=Shell.key(rn f T)(rn f Y)(rn f c)p in
 Receiver.worlds J U P H L->le J p(Family.price(Cost.digits(rn f h)))->
 derives J(Cost.bound(rn f ch)(rn f h)q)->
 derives J(paired U L U H(rn f n)(rn f D)(rn f E)q(rn f s)(rn f marks)(rn f Y)(rn f grade))->
 derives J(rename_formula f Z).

Lemma move G J f n D E c s marks T Y grade ch h Z (m:moves G J f)
 (go:consume G n D E c s marks T Y grade ch h Z):
 consume J(rn f n)(rn f D)(rn f E)(rn f c)(rn f s)(rn f marks)(rn f T)(rn f Y)(rn f grade)(rn f ch)(rn f h)(rename_formula f Z).
Proof.
 intros I g mv U P H L p q dst bill charge out;unfold q in charge,out.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite ArithmeticEquality.rename_term_comp in bill.
 repeat rewrite ArithmeticEquality.rename_term_comp in charge.
 repeat rewrite ArithmeticEquality.rename_term_comp in out.
 exact(go I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv) U P H L p dst bill charge out).
Qed.

Lemma write G W R V H L K CW CR CV CK n D E c s marks T Y g x y p ch h Z
 (src:Models.models G W R V H L K)(orig:derives G(raw CW CR))(eqs:derives G(six CV CK CW CR))
 (child:derives G(paired L K V H n D E c s marks T g))
 (l:derives G(erases CV CK n T x))(r:derives G(erases CV CK n Y y))(tree:derives G(SignedRows.row CV CK n p x y))
 (cp:le G c(Q ch))(tp:le G T(Q(Double.score h h)))(yp:le G Y(Q(Double.score h h)))
 (bill:le G p(Family.price(Cost.digits h)))(go:consume G n D E c s marks T Y g ch h Z):derives G Z.
Proof.
 pose(a:=Receiver.seed W V L);pose(z:=Add a(Add CW CV)).
 pose(left:=ArithmeticAdditionCancellation.extend_right G a(Add CW CV)).
 pose(right:=ArithmeticDigitBounds.extend_left G a(Add CW CV)).
 pose(inc:=Receiver.larger _ _ _ _ _ _ (Receiver.source G W V L)left).
 pose(w:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G CW CV)right).
 pose(v:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G CW CV)right).
 eapply(Receiver.allocate G(Workspace.price z));intros J f m P X M _ _ _ dst.
 pose proof(m _ orig)as O;rewrite model_rename in O;pose proof(m _ eqs)as S;rewrite model_ren in S.
 pose proof(m _ child)as body;rewrite Result.pair_ren in body.
 pose proof(m _ l)as lo;pose proof(m _ r)as hi;rewrite erases_ren in lo,hi.
 pose proof(m _ tree)as edge;unfold SignedRows.row in edge;rewrite fact_rename in edge.
 assert(room:le J(Workspace.price(rn f z))(rn f(Workspace.price z)))by(rewrite Conversion.room_ren;apply reflexive).
 pose(out:=Finish.convert J (rn f z) (rn f W)(rn f R)(rn f V)(rn f H)(rn f L)(rn f K)
  (rn f CW)(rn f CR)(rn f CV)(rn f CK)(rn f(Workspace.price z)) P X M
  (rn f n)(rn f D)(rn f E)(rn f c)(rn f s)(rn f marks)(rn f T)(rn f Y)(rn f g)(rn f x)(rn f y)(rn f p)
  (Models.move _ _ _ _ _ _ _ _ _ m src)O S dst(Receiver.move _ _ _ _ _ _ _ m inc)(m _ w)(m _ v)
  room body lo hi edge).
 exact(go J f m _ _ _ _ (rn f p)dst(m _ bill)
  (Cost.charge _ _ _ _ _ _ _ (m _ cp)(m _ tp)(m _ yp)(m _ bill))out).
Qed.

Theorem from_rows G W R V H OW OR OV OH L K n D E c s marks u A B T Y w a b e grade ch h Z
 (old:derives G(raw W R))(joint:derives G(six V H W R))(src:Models.models G OW OR OV OH L K)
 (child:derives G(paired L K OV OH n D E c s marks T grade))
 (op:derives G(erases V H n u w))(ca:derives G(erases V H(Succ n)A a))(cb:derives G(erases V H(Succ n)B b))
 (edge:derives G(SignedRows.row V H(Succ n)e a b))(left:derives G(Same.cut W R u A T))(right:derives G(Same.cut W R u B Y))
 (up:le G u(Q h))(ap:le G A(Q h))(bp:le G B(Q h))(ep:le G e(Q h))(cp:le G c(Q ch))
 (go:consume G n D E c s marks T Y grade ch h Z):derives G Z.
Proof.
 pose(t0:=Cut.accepted G W R Zero u A T h h old left up ap).
 pose(y0:=Cut.accepted G W R Zero u B Y h h old right up bp).
 eapply(Same.equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ old joint op ca cb edge left right up ap bp ep).
 intros J f m W1 R1 V1 H1 x y p orig eqs bill lo hi tree.
 pose proof(m _ child)as body;rewrite Result.pair_ren in body.
 exact(write J _ _ _ _ _ _ W1 R1 V1 H1 _ _ _ _ _ _ _ _ _ x y p (rn f ch)(rn f h)_
  (Models.move _ _ _ _ _ _ _ _ _ m src)orig eqs body lo hi tree (m _ cp)(m _ t0)(m _ y0)bill
  (move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m go)).
Qed.
Print Assumptions from_rows.
