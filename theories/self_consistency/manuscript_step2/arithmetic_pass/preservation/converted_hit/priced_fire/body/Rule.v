(** Contract the physical body conversion, including its selected inner
    proof, before transporting the result to the original caller family. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require Settings.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPricedReturn Require AtApplication Heights Shell.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptBodyConversionLeaf Require Leaf.
From ManuscriptPricedFire Require Frame Exposure Selected.
From ManuscriptPricedFireOne Require Leaf.
From ManuscriptPricedFireBody Require Account Input Resume.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Theorem selected G e a t d W P H K v C k ep kind tail
 (s:ManuscriptPricedFire.Frame.input G e a t)(head:Exposure.exposed G t d)
 (world:Receiver.worlds G W P H K)(known:derives G(ManuscriptPricedFire.Selected.packet e a t d W H K v))
 (shape:derives G(Eq(v 3)(Shell.key C(v 0)k ep)))(tag:derives G(ManuscriptPricedFireOne.Leaf.leaf k kind tail)):
 derives G(AtApplication.result e a(t 6)(t 7)).
Proof.
 pose(z:=AtApplication.pool e a);pose(M:=ManuscriptPricedFire.Frame.models s).
 pose(data:=Input.data a t d v).
 pose(body:=and_left _ _ _ known);pose(arg:=and_left _ _ _ (and_right _ _ _ known)).
 eapply(ManuscriptBodyConversionLeaf.Leaf.from_link G W P W H W K(e 18)(e 19)(e 16)(e 17)(Succ(e 4))
  (Input.label d)kind data C k ep tail (Account.operand z)(Account.operator z)z _ world body arg
  (Settings.phy_raw _ _ M)(Settings.phy_pass _ _ M)(Input.fired _ _ _ _ _ v s head)shape tag
  (Input.prices _ _ _ _ _ _ _ _ _ _ world known)(Input.active _ _ _ _ s)).
 - exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ known)))))))).
 - intros J f m U R X L Y q dst cut price typed.
   rewrite AtApplication.result_ren.
   pose proof(m _ known)as gen;rewrite ManuscriptPricedFire.Selected.packet_ren in gen.
   eapply(Resume.install J(act f e)(act f a)(act f t)(act f d)(rn f W)(rn f P)(rn f H)(rn f K)(act f v)
    U R X L Y q (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m s)(Models.move _ _ _ _ _ _ _ _ _ m world)
    gen dst cut typed).
   exact(Account.selected J(AtApplication.pool(act f e)(act f a))q (Heights.unit _ _ _ _) price).
Qed.
Print Assumptions selected.
