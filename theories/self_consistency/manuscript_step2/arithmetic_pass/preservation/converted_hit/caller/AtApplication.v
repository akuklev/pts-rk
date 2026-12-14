(** On the actual original application the second family is the literal
    codomain in field 6 and the old result is field 14. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPositiveRouting Require HitTyping Settings.
From ManuscriptHitGeneration Require Family.
From ManuscriptHitCommon Require Edge.
From ManuscriptHitCaller Require Caller FamilyPath.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).

Theorem family G z e a h v F l u m s t cf cu count B Pw Pr Pv Ph U P X K
 (models:derives G(HitTyping.models e))(site:HitTyping.site G e a h v F l u m s t cf cu count)
 (original:derives G(raw Pw Pr))(projected:derives G(six Pv Ph Pw Pr))
 (dst:derives G(raw U P))(recv:derives G(six X K U P))
 (v0:le G(e 12)z)(w0:le G(e 10)z)(pw:le G Pw U)(pv:le G Pv X)
 (uw:le G(FamilyPath.width z)U)(xw:le G(FamilyPath.width z)X)
 (choice:derives G(Family.comparison Pv Ph(a 0)B(a 6))):
 derives G(And(Caller.old_cut e a)(Edge.path X K(Succ(a 0))B(a 6))).
Proof.
 destruct site as [whole fn arg orig run left right fire].
 apply and_intro;[exact(orig 3 _ _ eq_refl)|].
 exact(FamilyPath.from_comparison G z (e 12)(e 13)(e 10)(e 11)Pw Pr Pv Ph U P X K
  (a 0)(a 1)(a 2)(a 9)(a 7)(a 3)(a 4)(a 5)(a 6)B(a 13)
  (Settings.old_raw _ _ models)(Settings.old_typing _ _ models)original projected dst recv v0 w0 pw pv uw xw
  (and_left _ _ _ fn)choice).
Qed.
Print Assumptions family.
