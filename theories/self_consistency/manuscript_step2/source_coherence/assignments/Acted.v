(** Substitution of an original semantic comparison at independently chosen
    sites. Both erased cuts are recovered from the given original cuts. *)
From Stdlib Require Import List.
From ManuscriptSourceAssignments Require SelectedCut.
From ManuscriptFixedSubstitute Require Prices.
From ManuscriptSignedSubstitution Require Receiver Receipt.
From ManuscriptUntaggedEquality Require Sites Family Midpoint.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.

Lemma signed_only G c B V H n d x y (result:derives G(Receipt.packet true c B V H n d x y)) :
 derives G(Sites.answer V H c n x y).
Proof.
 eapply ex_elim; [exact result|]. unfold shift_formula; rewrite Sites.answer_ren.
 match goal with |-derives (?F::?J) _ => pose (found:=here J F) end.
 exact (Sites.put _ _ _ _ _ _ _ (Var 0) (and_left _ _ _ found) (and_left _ _ _ (and_right _ _ _ found))).
Qed.

Theorem transport G O H W0 R0 v W R V K Ws Rs n k w a b x y price
 (base:derives G(raw W0 R0)) (old:derives G(TypingProgram.model O R0(Succ W0)H))
 (dst:derives G(raw W R)) (new:derives G(TypingProgram.model V R(Succ W)K))
 (scopes:derives G(raw Ws Rs)) (ow:derives G(Le O v)) (rw:derives G(Le W0 v))
 (ww:derives G(Le w v)) (raw_room:derives G(Le(it 1280 v)W)) (six_room:derives G(Le(it 1536 v)V))
 (kn:derives G(Le k n)) (scope:derives G(row Ws Rs Scope[n;w]))
 (left:derives G(row W R Substitute[k;w;a;x])) (right:derives G(row W R Substitute[k;w;b;y]))
 (eqn:derives G(Sites.answer O H price (Succ n) a b)) :
 derives G(Sites.answer V K (it 1120 v) n x y).
Proof.
 eapply Sites.take; [exact eqn|]. intros J f d m fit proof. rewrite Sites.answer_ren,ArithmeticTermTowerBounds.iterate_rename.
 pose proof (m _ base) as src; pose proof (m _ dst) as tgt; pose proof (m _ scopes) as inputs;
   rewrite model_rename in src,tgt,inputs.
 pose proof (m _ old) as s0; pose proof (m _ new) as s1; rewrite TypingViews.model_ren in s0,s1.
 pose proof (m _ raw_room) as a0; pose proof (m _ six_room) as a1; cbn[rename_formula] in a0,a1;
   rewrite ArithmeticTermTowerBounds.iterate_rename in a0,a1.
 pose proof (m _ scope) as sc; pose proof (m _ left) as l; pose proof (m _ right) as r; rewrite fact_rename in sc,l,r.
 exact (signed_only _ _ _ _ _ _ _ _ _ (Receiver.at_receiver J true (rn f v)(rn f O)(rn f H)(rn f W0)(rn f R0)
   (rn f W)(rn f R)(rn f V)(rn f K)(rn f Ws)(rn f Rs)(rn f W)(rn f R)(rn f W)(rn f R)
   (rn f n)(rn f k)(rn f w)d(rn f a)(rn f b)(rn f x)(rn f y) src s0 tgt s1
   (m _ ow)(m _ rw)(m _ ww)a0 a1 inputs tgt tgt (m _ kn) sc proof l r)).
Qed.

Section AtSites.
Variables (G:list formula) (Q O Tag W R V H z U P T L S K B D v:term).
Let e:=Midpoint.sites Q Tag W R V H.
Context (original:derives G(raw Q O)) (tables:derives G(Sites.tables e))
 (old_raw:derives G(raw B D)) (old_six:derives G(TypingProgram.model S D(Succ B)K))
 (dst:derives G(raw U P)) (new:derives G(TypingProgram.model T P(Succ U)L))
 (fee:derives G(Le(Midpoint.fee Q)W)) (vw:derives G(Le V z)) (rw:derives G(Le W z))
 (cut_room:derives G(Le(it Prices.raw z)U))
 (sw:derives G(Le S v)) (bw:derives G(Le B v)) (site_size:derives G(Le V v))
 (raw_room:derives G(Le(it 1280 v)U)) (six_room:derives G(Le(it 1536 v)T)).

Theorem at_sites n k u l r x y ut lt rt xt yt w a b c d price
 (kn:derives G(Le k n)) (scope:derives G(row Q O Scope[n;u]))
 (left:derives G(row Q O Substitute[k;u;l;x])) (right:derives G(row Q O Substitute[k;u;r;y]))
 (arg:derives G(Sites.site e n u ut w)) (left_in:derives G(Sites.site e(Succ n)l lt a))
 (right_in:derives G(Sites.site e(Succ n)r rt b)) (left_out:derives G(Sites.site e n x xt c))
 (right_out:derives G(Sites.site e n y yt d)) (before:derives G(Family.family e S K price (Succ n) l r)) :
 derives G(Sites.answer T L (it 1120 v) n c d).
Proof.
 pose (cut:=SelectedCut.selected G Q O Tag W R V H z U P n k u).
 pose (first:=cut l x ut lt xt w a c original tables dst fee vw rw cut_room kn scope left arg left_in left_out).
 pose (last:=cut r y ut rt yt w b d original tables dst fee vw rw cut_room kn scope right arg right_in right_out).
 pose (wa:=Payment.within _ _ _ _ _ 2 (and_left _ _ _ (and_right _ _ _ arg))).
 exact (transport G S K B D v U P T L W R n k w a b c d price old_raw old_six dst new
   (and_left _ _ _ (and_right _ _ _ tables)) sw bw (transitive _ _ _ _ wa site_size) raw_room six_room kn
   (and_right _ _ _ (and_right _ _ _ arg)) first last
   (Family.specialize _ _ _ _ _ _ _ _ _ _ _ _ before left_in right_in)).
Qed.
End AtSites.
Print Assumptions transport.
Print Assumptions at_sites.
