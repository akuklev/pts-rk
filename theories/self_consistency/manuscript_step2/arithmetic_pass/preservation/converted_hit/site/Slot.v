(** The physical positive-pass receiving raw and six widths occupy levels
    1280 and 1536. Both incoming paths fit by inclusion in the four child
    tables at level 1824; their table numbers fit level 2048. *)
From Stdlib Require Import List Lia.
From ManuscriptHitSite Require Import Gather Site.
From ManuscriptConvertedHit Require Case.
From ManuscriptHitCommon Require Edge.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Settings.
From ManuscriptCompactHit Require Children.
From ManuscriptOperandWeakening Require Install.
From ManuscriptPassRounds Require Import RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Definition extra both (e a:env) F:=if both:bool then Edge.path(e 6)(e 7)(a 0)(a 7)F else Eq Zero Zero.

Lemma donor G e n s t (base:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (path:derives G(Edge.path(e 6)(e 7)n s t)):Gather.donor G(Children.width(e 20))n s t.
Proof.
 pose(rr:=and_left _ _ _ fund);pose(tt:=and_left _ _ _(and_right _ _ _ fund)).
 refine(Gather.Build_donor _ _ _ _ _ (e 2)(e 3)(e 6)(e 7)(Settings.raw G e base)(Settings.dest_typing G e base) _ path).
 left;split;eapply left_equality;[apply ArithmeticEquality.ArithmeticEquality.symmetry;exact rr| |apply ArithmeticEquality.ArithmeticEquality.symmetry;exact tt|];
 apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.

Theorem from_hit both G e a h v F L U N x y cf cu c ofn oarg Z
 (base:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (hit:HitTyping.site G e a h v F L U N x y cf cu c)
 (kids:Gather.children G e a F L U N ofn oarg)
 (operand:derives G(Edge.path(e 6)(e 7)(a 0)(a 8)U))(operator:derives G(extra both e a F))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall P H M PH,
 let b:=Children.width(rn f(e 20)) in let src:=Site.frame b P H M(act f a) in
 let args:=Site.registers b PH(Succ(rn f(e 4)))(act f a)(rn f F)(rn f L)(rn f U)(rn f N)(rn f x)(rn f y)(rn f ofn)(rn f oarg) in
 Install.fit J(it 2048(rn f(e 20)))[P;H;M;PH]->derives J(Case.input src args)->derives J(Gather.included both src args)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(op:Gather.optional both G(Children.width(e 20))(a 0)(a 7)F).
 { destruct both;[exact(donor _ _ _ _ _ base fund operator)|exact tt]. }
 eapply(Gather.from_hit both G e a h v F L U N x y cf cu c (Children.width(e 20))ofn oarg Z
  base fund hit kids (reflexive _ _)(donor _ _ _ _ _ base fund operand)op).
 intros J f m P H M PH;cbv zeta;intros fee site path.
 unfold Children.width in fee,site,path;rewrite ArithmeticTermTowerBounds.iterate_rename in fee,site,path.
 apply(use J f m P H M PH);[|exact(Case.pack _ _ _ site)|exact path].
 intros t member;exact(transitive _ _ _ _ (fee _ member)(Children.storage J (rn f(e 20)))).
Qed.
Print Assumptions from_hit.
