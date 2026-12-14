(** Firing at the unmodified caller classifier a14 and grade a12. The
    receiver width depends on the original digit and the four model numbers
    used inside Slot.from_hit are eliminated before the result is returned. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptCompactHit Require Children.
From ManuscriptHitCommon Require Edge.
From ManuscriptConvertedHit Require Case.
From ManuscriptHitBound Require Height.
From ManuscriptHitPacket Require Answer.
From ManuscriptHitSite Require Gather Slot Site.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Opaque ArithmeticTermTowerBounds.iterate.

Definition width digit:=let b:=Children.width digit in it 8385(Add(Add b b)b).
Lemma price G digit:derives G(Le(width digit)(it 10213 digit)).
Proof.
 unfold width;change(derives G(Le(it 8385(Add(Add(Children.width digit)(Children.width digit))(Children.width digit)))
  (it(8385+(4+1824))digit))).
 rewrite (ArithmeticTermTowerBounds.iterate_add 8385),(ArithmeticTermTowerBounds.iterate_add 4).
 apply ArithmeticTermTowerBounds.monotone,Height.triple.
Qed.
Definition result both (e a:env) x y:=ManuscriptHitPacket.Answer.result both(width(e 20))(a 0)(a 1)(a 2)x y(a 14)(a 12)(a 7)(a 8).

From ManuscriptHitEndpoint Require Endpoint.

Theorem construct both G e a h v F L U N x y cf cu c ofn oarg
 (base:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (hit:HitTyping.site G e a h v F L U N x y cf cu c)
 (kids:Gather.children G e a F L U N ofn oarg)
 (operand:derives G(Edge.path(e 6)(e 7)(a 0)(a 8)U))(operator:derives G(Slot.extra both e a F)):
 derives G(result both e a x y).
Proof.
 eapply(Slot.from_hit both G e a h v F L U N x y cf cu c ofn oarg _ base fund hit kids operand operator).
 intros J f m P H M PH;cbv zeta;intros _ full edge.
 unfold result;rewrite ManuscriptHitPacket.Answer.result_ren;unfold width,Children.width;rewrite !ArithmeticTermTowerBounds.iterate_rename;
 cbn [rename_term];rewrite !ArithmeticTermTowerBounds.iterate_rename.
 exact(ManuscriptHitEndpoint.Endpoint.construct J both _ _ (Case.unpack _ _ _ full)edge).
Qed.
Print Assumptions construct.
Print Assumptions price.
