(** The old operator row pays for the depth and the caller's full product.
    The new operator contributes only the price of its certificate. *)
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptPricedOperator Require Fields.
From ManuscriptConvertedOperator Require Path.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPositiveDescent Require HeadGrade.
From ManuscriptDegreeDescent Require Import StayedLambda.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptProjectionCost Require Packet Receiver.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.

Theorem fields G e key a b C D v P H O S nD nE oldkey oldterm grade Z
 (M:derives G(Path.resources e))
 (previous:derives G(typed O S(e 6)nD nE oldkey oldterm(prod a b C D)grade))
 (small:derives G(Le O v))
 (op:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)key
     (HeadGrade.subject e)(HeadGrade.label e)(prod a b C D)(e 9)))
 (cost:derives G(Le key(it 1312 v)))
 (raw:derives G(model(Receiver.late_raw v)P(Succ(Receiver.late_raw v))))
 (six:derives G(TypingProgram.model(Receiver.late_six v)P(Succ(Receiver.late_raw v))H))
 (use:forall J f,TypingViews.moves G J f->forall B i j k,
   derives J(Body.stored(act f e)(rn f key)B i j k)->
   derives J(Or(Eq(Path.principal(act f e)B)(rn f(prod a b C D)))
     (Packet.fields(rn f(Receiver.late_six v))(rn f H)(rn f(Receiver.late_six v))(rn f H)
       (it 219(rn f(it 1312 v)))(rn f(e 6))(rn f(e 10))B(rn f C)(rn f D)))->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(bound:=transitive _ _ _ _ small(ArithmeticTermTowerBounds.increasing 1312 G v)).
 exact(Fields.from_pair G e key a b C D (it 1312 v)(Receiver.late_raw v)P(Receiver.late_six v)H Z
   M raw six op (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 previous) bound) cost
   (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 5 previous) bound)
   (Receiver.processed_raw _ _ _ (reflexive _ _))(Receiver.processed_six _ _)use).
Qed.
Print Assumptions fields.
