(** Carry the selected output together with its actual classifier substitution. *)
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCheckerFacts ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticModelCarrier.
From ManuscriptPricedBodyConversion Require Same Cost AtCut.
From ManuscriptPricedJoin Require Family.
From ManuscriptPricedReturn Require Shell.
From ManuscriptReachSetup Require Models.
From ManuscriptOperandWeakening Require Result.
From ManuscriptHitCommon Require Receiver.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptBodyConversionCommon Require Donor.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation paired:=CertificateLabels.paired.
Definition use G n D E c s marks T B u g ch h Z:=forall J f,TypingViews.moves G J f->forall Y U P H L p,
 let q:=Shell.key(rn f T)Y(rn f c)p in
 Receiver.worlds J U P H L->derives J(Same.cut U P(rn f u)(rn f B)Y)->
 le J p(Family.price(Cost.digits(rn f h)))->derives J(Cost.bound(rn f ch)(rn f h)q)->
 derives J(paired U L U H(rn f n)(rn f D)(rn f E)q(rn f s)(rn f marks)Y(rn f g))->derives J(rename_formula f Z).

Lemma move G J f n D E c s marks T B u g ch h Z (m:TypingViews.moves G J f)(go:use G n D E c s marks T B u g ch h Z):
 use J(rn f n)(rn f D)(rn f E)(rn f c)(rn f s)(rn f marks)(rn f T)(rn f B)(rn f u)(rn f g)(rn f ch)(rn f h)(rename_formula f Z).
Proof.
 intros I j mv Y U P S L p key bank cut paid cost row;unfold key in cost,row.
 repeat rewrite ArithmeticEquality.rename_term_comp in cut. repeat rewrite ArithmeticEquality.rename_term_comp in paid.
 repeat rewrite ArithmeticEquality.rename_term_comp in cost. repeat rewrite ArithmeticEquality.rename_term_comp in row.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(go I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv)Y U P S L p bank);
 assumption.
Qed.

Lemma join G n D E c s marks T B u g ch h Z Y W R U P S L p
 (raw:derives G(model W R(Succ W)))(cut:derives G(Same.cut W R u B Y))(bank:Receiver.worlds G U P S L)
 (paid:le G p(Family.price(Cost.digits h)))(cost:derives G(Cost.bound ch h(Shell.key T Y c p)))
 (row:derives G(paired U L U S n D E(Shell.key T Y c p)s marks Y g))(go:use G n D E c s marks T B u g ch h Z):
 derives G Z.
Proof.
 pose(a:=ArithmeticAdditionCancellation.extend_right G W U);pose(b:=ArithmeticDigitBounds.extend_left G W U).
 eapply(Receiver.allocate G(Add W U));intros J f m P' S' L' _ _ _ dst.
 pose proof(m _ raw)as rw;rewrite model_rename in rw.
 pose proof(m _ cut)as ct;rewrite Donor.cut_ren in ct.
 pose proof(m _ row)as child;rewrite Result.pair_ren,Shell.key_ren in child.
 eapply(go J f m (rn f Y)_ P' S' L' (rn f p) dst).
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ a)rw(Models.raw dst)ct).
 - exact(m _ paid).
 - pose proof(m _ cost)as charge;rewrite Cost.bound_ren,Shell.key_ren in charge;exact charge.
 - exact(Receiver.pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     (Models.move _ _ _ _ _ _ _ _ _ m bank)dst(Receiver.same _ _ _ (m _ b))child).
Qed.

Lemma consume G W R n D E c s marks T Y B u g ch h Z (raw:derives G(model W R(Succ W)))
 (cut:derives G(Same.cut W R u B Y))(go:use G n D E c s marks T B u g ch h Z):
 AtCut.consume G n D E c s marks T Y g ch h Z.
Proof.
 intros J f m U P S L p q dst bill charge out.
 pose proof(m _ raw)as rw;rewrite model_rename in rw.
 pose proof(m _ cut)as ct;rewrite Donor.cut_ren in ct.
 exact(join J _ _ _ _ _ _ (rn f T)(rn f B)(rn f u)_ _ _ _ _ _ _ _ _ _ _ _
 rw ct dst bill charge out (move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m go)).
Qed.
Print Assumptions consume.
