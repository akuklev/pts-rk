(** The old application cut uses the incoming operand, although the hit
    link and new operand certificate refer to its processed output. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPositiveRouting Require HitTyping.
From ManuscriptHitFamilies Require Rows.
From ManuscriptHitCaller Require SubjectStep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition input_tables (e:env) L K V H X S:env:=fields[e 14;e 15;e 12;e 13;L;K;V;H;X;S](fun _=>Zero).
Definition old_cut (e a:env):=fact(e 11)(Succ(e 10))Substitute[Zero;a 8;a 6;a 14].
Theorem at_application G e a h v F l u m s t cf cu count L K V H X S q
 (site:HitTyping.site G e a h v F l u m s t cf cu count)
 (operand:derives G(CertificateLabels.paired L K V H(a 0)(a 1)(a 2)q u m(a 5)(a 11)))
 (edge:derives G(Rows.result X X S(a 0)u(a 8))):
 derives G(And(old_cut e a)(SubjectStep.holds(input_tables e L K V H X S)(a 0)(a 1)(a 2)
  (a 10)(a 8)v q u m(a 5)(a 11))).
Proof.
 destruct site as [whole fn arg orig run left right fire].
 exact(and_intro _ _ _ (orig 3 _ _ eq_refl)(and_intro _ _ _ arg(and_intro _ _ _ operand edge))).
Qed.
Print Assumptions at_application.
