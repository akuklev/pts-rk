(** Initialize the held operand on the output of the literal operand pass.
    The input Scope table supplies the price even when the pass, its raw
    service, and the paired typing have larger widths. *)
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions.
From ManuscriptArithmeticPass Require DegreeProgram RawViews.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptCompactPassInput Require Wires.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDeletionConversion Require OperandDonor.
From ManuscriptDeletionInitial Require Initial.
From ManuscriptCompactDonor Require Processed WirePrice.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation cap:=OperandDonor.width.
Theorem from_pass G p z S n s h B J F A d t l count V H W R M N D E c T g P L
 (input:derives G(RawViews.old z S))
 (subject:derives G(RawViews.sc z S n s))(marks:derives G(RawViews.sc z S n h))
 (passes:derives G(DegreeProgram.table B F A J))(service:derives G(RawViews.old F A))
 (pass:derives G(DegreeProgram.pass B J d s h t l count))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (pair:derives G(CertificateLabels.paired M N V H n D E c t l T g))
 (dst:derives G(model(cap p)P(Succ(cap p))))(recv:derives G(TypingProgram.model(cap p)P(Succ(cap p))L))
 (depth:derives G(Le n(Succ(p 0))))(room:derives G(Le(Exp(Exp(Exp z)))(Add(p 30)n))):
 derives G(Initial.initialized p L n t).
Proof.
 pose(bounds:=Wires.from_row G z S B J F A d n s h t l count input subject marks passes service pass).
 eapply Processed.from_typing;[exact raw|exact six|exact(and_left _ _ _ pair)|exact dst|exact recv|exact depth|].
 exact(transitive _ _ _ _ (WirePrice.priced _ _ _ _ _ _ subject(and_left _ _ _ bounds))room).
Qed.
Print Assumptions from_pass.
