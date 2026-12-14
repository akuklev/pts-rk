(** The signed equality used for source comparison cannot be converted into
    a full-tag family by adding a signed coercion at each zero-rank product.
    The original two numeral codes are observable in the Church tuple. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require ProjectionModels.
From AgreementIntegration Require AgreementProductView.
From AgreementIntegration Require AgreementProjectedRanks AgreementProjectedRows.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Definition row (p:env) op xs:=(fact(p 1)(Succ(p 0))op xs).
Theorem zero_bridge G p n i j A B C D x y ep
 (tables:AgreementProjectedRows.supply G p)
 (actual:derives G(row p Code[n;TypingProgram.prod i j A B;x]))
 (comparison:derives G(row p Code[n;TypingProgram.prod(nc 0)(nc 0)C D;y]))
 (edge:derives G(row p Tree[n;ep;x;y])):derives G(And(Eq i(nc 0))(Eq j(nc 0))).
Proof.
 exact(AgreementProjectedRanks.grades G p n i j(nc 0)(nc 0)A B C D x y ep tables actual comparison edge).
Qed.
Theorem at_source G z R H n i j A B C D x y ep
 (raw:derives G(model z R(Succ z)))(six:derives G(TypingProgram.model z R(Succ z)H))
 (actual:derives G(fact H(Succ z)Code[n;TypingProgram.prod i j A B;x]))
 (comparison:derives G(fact H(Succ z)Code[n;TypingProgram.prod(nc 0)(nc 0)C D;y]))
 (edge:derives G(fact H(Succ z)Tree[n;ep;x;y])):derives G(And(Eq i(nc 0))(Eq j(nc 0))).
Proof.
 eapply(ProjectionModels.at_source G z R H _ raw six);intros J f S P K m tables _ _.
 pose proof(m _ actual)as l;pose proof(m _ comparison)as r;pose proof(m _ edge)as path.
 rewrite fact_rename in l,r,path;cbn [map rename_term] in l,r,path.
 rewrite AgreementProductView.product_ren in l,r.
 exact(zero_bridge _ _ _ _ _ _ _ _ _ _ _ _ tables l r path).
Qed.
Theorem excludes_bridge G z R H n i j A B C D x y ep
 (raw:derives G(model z R(Succ z)))(six:derives G(TypingProgram.model z R(Succ z)H))
 (actual:derives G(fact H(Succ z)Code[n;TypingProgram.prod i j A B;x]))
 (comparison:derives G(fact H(Succ z)Code[n;TypingProgram.prod(nc 0)(nc 0)C D;y]))
 (positive:derives G(Not(And(Eq i(nc 0))(Eq j(nc 0))))):
 derives G(Not(fact H(Succ z)Tree[n;ep;x;y])).
Proof.
 apply imp_intro. eapply imp_elim;[apply under;exact positive|].
 eapply at_source;[apply under;exact raw|apply under;exact six|apply under;exact actual|
  apply under;exact comparison|apply here].
Qed.
Print Assumptions excludes_bridge.
