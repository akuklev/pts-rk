(** Principal deletion of a single body conversion over a sort, variable,
    or product certificate, on the full and label outputs of a flag-one link. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptPricedDeletion Require Ledger Leaves.
From ManuscriptPricedReturn Require Shell.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptBodyConversionLeaf Require Peel Selected Output.
From ManuscriptBodyConversionCommon Require Common.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Local Abbreviation Q := Double.ceiling.
Local Abbreviation le G x y := (derives G(Le x y)).
Definition use := Output.use.

Theorem from_link G W R V H L K CW CR PW PH degree annotation kind a A k ep tail d h h0 Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (pass:derives G(DegreeProgram.table PW CW CR PH))(link:derives G(Selected.hit PW PH degree annotation a))
 (physical:derives G(Peel.shape a A k ep))(leaf:derives G(Eq k(unary(Leaves.tag kind)tail)))
 (paid:Ledger.inputs G a d h)(up:le G(a 11)(Q h0))(kp:le G(a 5)(Q h0))
 (go:use G a d h h0 Z):derives G Z.
Proof.
 pose(parent:=Peel.physical _ _ _ _ _ _ _ _ _ physical body).
 pose(bill:=Peel.price _ _ _ _ _ _ physical kp).
 eapply(Selected.from_link G W R V H L K CW CR PW PH degree annotation kind a A k ep tail d h Z
  source body operand raw pass link physical leaf paid).
 intros J f mv p T c recv cut pair cp.
 pose proof(mv _ parent)as old;rewrite Computation.old_body_ren in old.
 unfold Computation.old_body,Models.row,Computation.body_fields,Peel.literal,Peel.inner,mapped in old.
 cbn [List.nth] in old;rewrite Shell.key_ren in old.
 pose proof(mv _ operand)as arg;rewrite Computation.old_operand_ren in arg.
 pose proof(mv _ bill)as limit;cbn [rename_formula]in limit;rewrite Shell.key_ren in limit.
 eapply(Common.from_pairs J (rn f W)(rn f R)(rn f V)(rn f H)(rn f L)(rn f K)
  (p 12)(p 13)(p 14)(p 15)(p 16)(p 17)
  (rn f(a 0))(rn f(a 1))(rn f(a 2))(rn f(a 3))(rn f(a 4))(rn f A)(rn f(a 8))(rn f k)(rn f ep)
  (rn f(a 6))(rn f(a 7))(rn f(a 9))(rn f(a 10))(rn f(a 11))(rn f(a 12))c(rn f(a 13))(rn f(a 14))T
  (Ledger.height(rn f d)(rn f h))(rn f h0)(rename_formula f Z)
  (Models.move _ _ _ _ _ _ _ _ _ mv source)recv old arg pair cut(mv _ up)limit cp).
 intros I j ext Y U P H' L' eqp q worlds cls signed bound out.
 exact(Output.move _ _ _ _ _ _ _ _ mv go I j ext U P H' L' Y q worlds cls bound out).
Qed.
Print Assumptions from_link.
