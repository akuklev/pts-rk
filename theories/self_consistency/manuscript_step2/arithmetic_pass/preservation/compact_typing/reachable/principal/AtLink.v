(** Consume the compact models, both processed paired children, and the
    flag-one link exported by Shared.at_hit. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDeletionWalk Require Import Invariant Services.
From ManuscriptDeletionConversion Require Bank Case.
From ManuscriptCompactHit Require Joint Shared.
From ManuscriptSignedSubstitution Require Frame.
From ManuscriptReachPrincipal Require PrincipalBody PrincipalInput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition fields (a:env) F L u hm s m b c q i:=match i with
 |14=>F|15=>L|16=>u|17=>hm|18=>s|19=>m|20=>b|21=>c|22=>q|_=>a i end.
Definition key (a:env)b c:=PrincipalBody.key(a 3)(a 4)(a 5)b(a 6)c.

Theorem from_joint G p B R H K PH (a:env) degree F L u hm s m b c q Z
 (tables:Shared.tables G B R H K PH)(E:derives G(fixed p))(fund:derives G(Bank.ready p))
 (br:le G B(p 3))(bs:le G B(p 0))(bl:le G B(p 18))(lab:le G(p 18)(p 16))
 (given:derives G(Joint.evidence B R H K PH a degree F L u hm s m(key a b c)q))
 (use:PrincipalInput.consume G p(fields a F L u hm s m b c q)Z):derives G Z.
Proof.
 destruct tables as [[[raw six] labels] pass].
 pose(banks:=raw_banks _ p E);pose(dst:=model_at banks 0 ltac:(cbn;auto)).
 pose(old:=ManuscriptSignedSubstitution.Frame.get _ (Case.machine p) Frame.six0(and_left _ _ _ fund)).
 pose(copy:=PrincipalInput.copy_pair G B R B H B K(p 3)(p 2)(p 0)(p 1)(p 18)(p 19)).
 pose(num:=fun xs=>ArithmeticModelCarrier.original_fact G B (p 3)R(p 2)Natural xs br raw dst).
 pose(rest:=and_right _ _ _ given);pose(i:=and_left _ _ _ rest);pose(tail0:=and_right _ _ _ rest).
 pose(g:=and_left _ _ _ tail0);pose(pair:=and_right _ _ _ tail0).
 pose(L0:=receiver _ p 2 _ eq_refl E).
 eapply(PrincipalInput.from_pairs G p(fields a F L u hm s m b c q)B PH B R degree Z E fund lab raw
  (transitive _ _ _ _ br(transitive _ _ _ _(sz _ _ banks)(zw _ _ banks)))pass(and_left _ _ _ given)(num _ i)(num _ g)).
 - exact(copy _ _ _ _ _ _ _ _ raw six labels dst old L0 br bs bl(and_left _ _ _ pair)).
 - exact(copy _ _ _ _ _ _ _ _ raw six labels dst old L0 br bs bl(and_right _ _ _ pair)).
 - exact use.
Qed.
Print Assumptions from_joint.
