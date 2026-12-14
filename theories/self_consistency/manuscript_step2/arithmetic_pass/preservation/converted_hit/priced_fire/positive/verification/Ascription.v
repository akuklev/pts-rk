(** Check the two public sentences against physical register numbers.
    Keep the imported 53-field application premise exactly as supplied. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticQuantifierBlocks.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Double Composition.
From ManuscriptHitCommon Require Edge.
From ManuscriptPricedFireClosed Require Matrix.
From ManuscriptPricedPositive Require Endpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation sh:=shift_term.
Definition old_key(z:env):=TypingProgram.node CApplication[z 25;z 26;z 27;z 28;z 29;z 30;z 31;z 32].
Definition allowance(z:env):=Double.ceiling(Composition.weight(z 20)(old_key z)).
Definition key(z:env):=Eq(z 48)(TypingProgram.node CConversion[z 53;TypingProgram.prod(z 25)(z 26)(z 27)(z 28);
 TypingProgram.node CAbstraction[z 54;z 55;z 56;z 57;z 58;z 59];z 60]).
Definition leaf(z:env):=Or(Eq(z 59)(unary CSort(z 61)))(Or(Eq(z 59)(unary CVar(z 61)))(Eq(z 59)(unary CProduct(z 61)))).
Definition typed(z:env):=BEx(allowance z)
 (CertificateLabels.paired(sh(z 8))(sh(z 9))(sh(z 6))(sh(z 7))(sh(z 22))(sh(z 23))(sh(z 24))
  (Var 0)(sh(z 43))(sh(z 44))(sh(z 36))(sh(z 34))).
Definition forward(z:env):=
 let V:=z 6 in let H:=z 7 in let n:=z 22 in let src:=TypingProgram.ap(z 29)(z 30) in
 let er:=TypingProgram.ap(z 62)(z 50) in
 And(Edge.code V H n src er)
 (BEx V(And(Edge.code(sh V)(sh H)(sh n)(sh(z 43))(Var 0))
 (BEx(sh(allowance z))(Edge.tree(sh(sh V))(sh(sh H))(sh(sh n))(Var 0)(sh(sh er))(Var 1))))).
Definition op_edge(z:env):=And(Edge.rows(z 6)(z 7)(z 22)(z 29)(z 39)(z 62)(z 63)(z 64))
 (Composition.ticket(z 20)(z 31)(z 64)).
Definition physical(z:env)Z:=Imp(Matrix.input z(fun i=>z(22+i))(fun i=>z(37+i)))(Imp(key z)(Imp(leaf z)Z)).
Theorem weak:derives [] (ArithmeticQuantifierBlocks.alls 62(physical Var(typed Var))).
Proof. exact(Endpoint.universal false). Qed.
Theorem strong:derives [] (ArithmeticQuantifierBlocks.alls 65
 (physical Var(Imp(op_edge Var)(And(typed Var)(forward Var))))).
Proof. exact(Endpoint.universal true). Qed.
Print Assumptions weak.
Print Assumptions strong.
