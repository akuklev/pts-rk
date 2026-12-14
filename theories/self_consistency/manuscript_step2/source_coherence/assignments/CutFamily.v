(** The signed action on an original comparison is uniform over all
    choices of result translations and erasures. The child supplies its
    semantic family at the two original body sites. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceAssignments Require Acted Raising.
From ManuscriptUntaggedEquality Require Sites Family Midpoint.
From ManuscriptFixedSubstitute Require Prices.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R (Succ W) H).
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.

Theorem substituted G (p:nat->term) n k u l r x y ut lt rt w a b price
 (e:=Raising.sites_of p) (z:=p 7)
 (src:derives G(raw (p 0)(p 1))) (tables:derives G(Sites.tables e))
 (base:derives G(raw (p 14)(p 15))) (old:derives G(six (p 12)(p 13)(p 14)(p 15)))
 (dst:derives G(raw (p 8)(p 9))) (new:derives G(six (p 10)(p 11)(p 8)(p 9)))
 (fee:derives G(Le(Midpoint.fee(p 0))(p 3))) (vw:derives G(Le(p 5)z)) (rw:derives G(Le(p 3)z))
 (ow:derives G(Le(p 12)z)) (bw:derives G(Le(p 14)z))
 (raw_room:derives G(Le(it Prices.raw z)(p 8))) (six_room:derives G(Le(it 1536 z)(p 10)))
 (kn:derives G(Le k n)) (scope:derives G(row (p 0)(p 1) Scope[n;u]))
 (left:derives G(row (p 0)(p 1) Substitute[k;u;l;x])) (right:derives G(row (p 0)(p 1) Substitute[k;u;r;y]))
 (arg:derives G(Sites.site e n u ut w)) (left_in:derives G(Sites.site e(Succ n)l lt a))
 (right_in:derives G(Sites.site e(Succ n)r rt b)) (before:derives G(Family.family e (p 12)(p 13)price(Succ n)l r)) :
 derives G(Family.family e (p 10)(p 11)(it 1120 z)n x y).
Proof.
 apply Family.introduce; intros J f xt c yt d m L R. rewrite ArithmeticTermTowerBounds.iterate_rename.
 subst e z. pose(q:=Raising.moved f p).
 pose proof(m _ src) as source; pose proof(m _ base) as prior; pose proof(m _ dst) as last;
   rewrite model_rename in source,prior,last.
 pose proof(m _ old) as prior_six; pose proof(m _ new) as last_six; rewrite TypingViews.model_ren in prior_six,last_six.
 pose proof(m _ tables) as F; rewrite Sites.tables_ren in F; unfold Sites.tables in F; rewrite !Raising.sites_moved in F.
 pose proof(m _ fee) as pay; cbn[rename_formula] in pay; rewrite Midpoint.fee_ren in pay.
 pose proof(m _ raw_room) as U; pose proof(m _ six_room) as V; cbn[rename_formula] in U,V;
   rewrite ArithmeticTermTowerBounds.iterate_rename in U,V.
 pose proof(m _ scope) as sc; pose proof(m _ left) as lc; pose proof(m _ right) as rc; rewrite fact_rename in sc,lc,rc.
 pose proof(m _ arg) as a0; pose proof(m _ left_in) as a1; pose proof(m _ right_in) as a2;
   rewrite Raising.site_move in a0,a1,a2.
 pose proof(m _ before) as eqn; rewrite Raising.family_move in eqn.
 unfold Sites.site in L,R; rewrite !Raising.sites_moved in L,R.
 exact (Acted.at_sites J (q 0)(q 1)(q 2)(q 3)(q 4)(q 5)(q 6)(q 7)(q 8)(q 9)(q 10)(q 11)
   (q 12)(q 13)(q 14)(q 15)(q 7) source F prior prior_six last last_six pay (m _ vw)(m _ rw) U
   (m _ ow)(m _ bw)(m _ vw)
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 1280 Prices.raw ltac:(vm_compute;lia) J (q 7)) U) V
   (rn f n)(rn f k)(rn f u)(rn f l)(rn f r)(rn f x)(rn f y)(rn f ut)(rn f lt)(rn f rt)
   xt yt (rn f w)(rn f a)(rn f b)c d(rn f price) (m _ kn) sc lc rc a0 a1 a2 L R eqn).
Qed.
Print Assumptions substituted.
