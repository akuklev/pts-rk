(** Install the three rows consumed by positive cap descent at a selected
    variable. The two processed child certificates can be arbitrary. *)
From Stdlib Require Import List.
From ManuscriptFiringDomain Require Selected.
From ManuscriptPositiveRouting Require HitTyping Settings.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From PTSrk.SelfConsistency Require Import ArithmeticShiftCancellation ArithmeticFactTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Section Hit.
Variables(G:list formula)(e a:nat->term)(ci cu oldh oldv h v x y countF countU count A index ca cb:term).
Let f:=lam A(var index). Let l:=lam(SubjectTags.grades ca cb)(var index).
Context (M:derives G(HitTyping.models e))
 (site:HitTyping.site G e a oldh oldv f l h v x y countF countU count)
 (fn:derives G(HitTyping.pair e(a 0)(a 1)(a 2)ci f l(HitTyping.product a)(a 13)))
 (arg:derives G(HitTyping.pair e(a 0)(a 1)(a 2)cu h v(a 5)(a 11)))
 (zero_index:derives G(fact(e 3)(Succ(e 2))Natural[index;Zero])).
Lemma residual:derives G(HitTyping.pair e(a 0)(a 1)(a 2)cu x y(a 5)(a 12)).
Proof.
 eapply Selected.contract;[exact(Settings.dest_typing _ _ M)|exact(Settings.dest_labels _ _ M)|
 exact(Settings.raw _ _ M)|exact(Settings.dest_pass _ _ M)|exact zero_index|exact fn|exact arg| | |].
 - eapply Settings.original;[exact M|exact(HitTyping.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ site 0 _ _ eq_refl)].
 - eapply Settings.original;[exact M|exact(HitTyping.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ site 1 _ _ eq_refl)].
 - eapply Settings.copied;[exact M|exact(HitTyping.fired _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)].
Qed.
Theorem packet:derives G(HitTyping.packet e a f l h v x y).
Proof. apply(HitTyping.put _ _ _ _ _ _ _ _ _ ci cu cu(a 5));exact(and_intro _ _ _ fn(and_intro _ _ _ arg residual)). Qed.
Theorem shifted_result
 (outside:derives G(fact(e 3)(Succ(e 2))Shift[Zero;a 5;a 6])):
 derives G(HitTyping.pair e(a 0)(a 1)(a 2)cu x y(a 14)(a 12)).
Proof.
 pose(cut:=Settings.original _ _ M _ _ (HitTyping.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ site 3 _ _ eq_refl)).
 pose(eq:=ArithmeticShiftCancellation.cancel _ _ _ _ _ _ _ _ (Settings.raw _ _ M)outside cut).
 apply and_intro;[|exact(and_right _ _ _ residual)].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [a 0;a 1;a 2;cu;x;a 5;a 12]);[|exact(and_left _ _ _ residual)].
 repeat split;first[apply eq_reflexivity|apply symmetry;exact eq|exact tt].
Qed.
End Hit.
Print Assumptions packet.
Print Assumptions shifted_result.
