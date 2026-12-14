(** The actual positive-pass hit supplies the comparison and original grade
    rows even when its pass table and both processed child tables differ. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptPositiveRouting Require HitTyping Settings.
From ManuscriptHitGeneration Require Tables Report Endpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Definition operator_bank(e a:env):env:=fun i=>nth i[e 6;e 7;e 2;e 3;e 8;e 9;a 0;a 1;a 2;a 13]Zero.
Theorem visit G e a oldh oldv F L U N x y cf cu c op arg Z
 (M:derives G(HitTyping.models e))(site:HitTyping.site G e a oldh oldv F L U N x y cf cu c)
 (fn:derives G(HitTyping.pair e(a 0)(a 1)(a 2)op F L(HitTyping.product a)(a 13)))
 (val:derives G(HitTyping.pair e(a 0)(a 1)(a 2)arg U N(a 5)(a 11)))
 (use:forall J f,moves G J f->forall p r,let b:=act f(operator_bank e a) in Tables.bank J b p->
 derives J(Report.result(Endpoint.received b p(rn f(a 0))(rn f(a 1))(rn f(a 2))(rn f U)(rn f N)(rn f x)(rn f y)
 (rn f(a 6))(rn f(a 11))(rn f(a 12))(rn f F))r)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(orig:=HitTyping.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ site).
 pose(copy:=Settings.original _ _ M).
 eapply(Endpoint.visit G(operator_bank e a)(e 2)(e 5)(Succ(e 4))op arg F L U N x y (a 3)(a 4)(a 5)(a 6)(a 11)(a 12)Z).
 - exact(and_intro _ _ _ (Settings.dest_typing _ _ M)(Settings.dest_labels _ _ M)).
 - exact(Settings.raw _ _ M).
 - exact(Settings.dest_pass _ _ M).
 - exact(Settings.copied _ _ M _ _(HitTyping.fired _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)).
 - exact fn.
 - exact val.
 - exact(copy _ _(orig 0 _ _ eq_refl)).
 - exact(copy _ _(orig 1 _ _ eq_refl)).
 - exact use.
Qed.
Print Assumptions visit.
