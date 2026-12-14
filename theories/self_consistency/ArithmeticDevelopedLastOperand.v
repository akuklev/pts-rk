(** At the final sweep the completed right child's zero stamp certifies
    its actual reduct as a normal term in a checked observer. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformSweepBetaSource ArithmeticUniformSweepProvenance
 ArithmeticUniformHistoryStamp ArithmeticDevelopedOperandDeadline ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticDevelopedDeadline.
Module ArithmeticDevelopedLastOperand.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Lemma cap_inst A p n t g d:inst d(live A(ren S p)(Var 0)(shift_term n)(shift_term t)(shift_term g))=live A p d n t g.
Proof. unfold inst;rewrite ArithmeticUniformHistoryStamp.live_sub,!instantiate_shift_term;
 apply ArithmeticUniformHistoryStamp.live_ext;intro i;apply instantiate_shift_term. Qed.
Definition last G A p d kind s r P goal (fr:ArithmeticUniformSweepBetaSource.frame G p kind s d r P)
 (kids:derives G(ArithmeticUniformSweepProvenance.call A p d kind s r))(time:derives G(Eq d Zero))
 (go:forall J f N,mv G J f->derives J(conditions N)->derives J(nf N(rn f(s 1))(rn f(r 6)))->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 pose proof(eq_subst G d Zero(live A(ren S p)(Var 0)(shift_term(s 1))(shift_term(r 6))(shift_term(s 7))))as subst0;
 rewrite !cap_inst in subst0.
 exact(ArithmeticDevelopedDeadline.zero_normal G A p(s 1)(r 6)(s 7)goal(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr)
   (subst0 time(ArithmeticDevelopedOperandDeadline.child G A p d kind s r P fr kids))go).
Defined.
End ArithmeticDevelopedLastOperand.
Print Assumptions ArithmeticDevelopedLastOperand.last.
