(** A scoped original Shift at either end transports a whole comparison
    family. The two lower sites are constructed from their original scopes. *)
From Stdlib Require Import List.
From ManuscriptSourceAssignments Require SignedSites.
From ManuscriptSourceCoherence Require UntaggedRows SubstituteState.
From ManuscriptSignedShift Require Schedule.
From ManuscriptErasureShift Require Carrier.
From ManuscriptUntaggedEquality Require Import Sites Family.
From ManuscriptUntaggedEquality Require Midpoint LogicalCases.
From ManuscriptLookupCoherence Require ContextLookup.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingViews TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R (Succ W) H).
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Definition sites_of (p:nat->term) := Midpoint.sites (p 0) (p 2) (p 3) (p 4) (p 5) (p 6).
Definition moved f (p:nat->term) i := rn f (p i).

Lemma sites_moved f p i : act f (sites_of p) i = sites_of (moved f p) i.
Proof.
 destruct i as [|[|[|[|[|[|i]]]]]]; unfold act,sites_of,Midpoint.sites,moved; cbn[nth];
   first [reflexivity|apply SubstituteState.width_ren|destruct i; reflexivity].
Qed.
Lemma family_move p V H z n t r f : rename_formula f (family (sites_of p) V H z n t r)
 = family (sites_of (moved f p)) (rn f V) (rn f H) (rn f z) (rn f n) (rn f t) (rn f r).
Proof. rewrite Family.family_ren. apply ContextLookup.family_tables,sites_moved. Qed.
Lemma site_move p n t h a f : rename_formula f (site (sites_of p) n t h a)
 = site (sites_of (moved f p)) (rn f n) (rn f t) (rn f h) (rn f a).
Proof. rewrite Sites.site_ren. unfold Sites.site. rewrite !sites_moved. reflexivity. Qed.
Local Ltac sites_in h := unfold Sites.site,Sites.tables in h; rewrite !sites_moved in h.

Record funding G (p:nat->term) := {
 original : derives G (raw (p 0) (p 1));
 tables : derives G (Sites.tables (sites_of p));
 choose_raw : derives G (Le (Midpoint.fee (p 0)) (p 3));
 choose_six : derives G (Le (Midpoint.fee (p 0)) (p 5));
 middle_raw : derives G (raw (p 8) (p 9));
 middle_six : derives G (six (p 10) (p 11) (p 8) (p 9));
 output_raw : derives G (raw (p 13) (p 14));
 output_six : derives G (six (p 15) (p 16) (p 13) (p 14));
 translate_room : derives G (Le (Workspace.price (UntaggedRows.width (p 0))) (p 3));
 first_six : derives G (Le (p 5) (p 7));
 first_raw : derives G (Le (p 3) (p 7));
 erasure_raw : derives G (Le (Carrier.receiver (p 7)) (p 8));
 erasure_six : derives G (Le (Carrier.receiver (p 7)) (p 10));
 second_six : derives G (Le (p 10) (p 12));
 second_raw : derives G (Le (p 8) (p 12));
 signed_raw : derives G (Le (Schedule.receiver (p 12)) (p 13));
 signed_six : derives G (Le (Schedule.receiver (p 12)) (p 15))
}.
Lemma move_funding G J f p (m:mv G J f) (bank:funding G p) : funding J (moved f p).
Proof.
 destruct bank as [o t cw cv r s x y room a b c d g h i j].
 constructor; unfold moved.
 - pose proof (m _ o) as A; rewrite model_rename in A; exact A.
 - pose proof (m _ t) as A; rewrite Sites.tables_ren in A. sites_in A. exact A.
 - pose proof (m _ cw) as A; cbn[rename_formula] in A; rewrite Midpoint.fee_ren in A; exact A.
 - pose proof (m _ cv) as A; cbn[rename_formula] in A; rewrite Midpoint.fee_ren in A; exact A.
 - pose proof (m _ r) as A; rewrite model_rename in A; exact A.
 - pose proof (m _ s) as A; rewrite TypingViews.model_ren in A; exact A.
 - pose proof (m _ x) as A; rewrite model_rename in A; exact A.
 - pose proof (m _ y) as A; rewrite TypingViews.model_ren in A; exact A.
 - pose proof (m _ room) as A; cbn[rename_formula] in A; rewrite LogicalCases.fee_ren,SubstituteState.width_ren in A; exact A.
 - exact (m _ a).
 - exact (m _ b).
 - pose proof (m _ c) as A; cbn[rename_formula] in A; unfold Carrier.receiver,Carrier.start,Schedule.receiver,
     Schedule.shifts,Schedule.middle in A; rewrite !ArithmeticTermTowerBounds.iterate_rename in A; exact A.
 - pose proof (m _ d) as A; cbn[rename_formula] in A; unfold Carrier.receiver,Carrier.start,Schedule.receiver,
     Schedule.shifts,Schedule.middle in A; rewrite !ArithmeticTermTowerBounds.iterate_rename in A; exact A.
 - exact (m _ g).
 - exact (m _ h).
 - pose proof (m _ i) as A; cbn[rename_formula] in A; unfold Schedule.receiver,Schedule.shifts,Schedule.middle in A;
     rewrite !ArithmeticTermTowerBounds.iterate_rename in A; exact A.
 - pose proof (m _ j) as A; cbn[rename_formula] in A; unfold Schedule.receiver,Schedule.shifts,Schedule.middle in A;
     rewrite !ArithmeticTermTowerBounds.iterate_rename in A; exact A.
Qed.

Theorem with_sites G p n k t x r y h a j b price
 (bank:funding G p) (kn:derives G(Le k n)) (sx:derives G(row(p 0)(p 1)Shift[k;t;x]))
 (sy:derives G(row(p 0)(p 1)Shift[k;r;y]))
 (left:derives G(site(sites_of p)n t h a)) (right:derives G(site(sites_of p)n r j b))
 (lower:derives G(family(sites_of p)(p 10)(p 11)price n t r)) :
 derives G(family(sites_of p)(p 15)(p 16)(p 15)(Succ n)x y).
Proof.
 apply Family.introduce; intros J f h' a' j' b' m L R.
 pose (q := moved f p). destruct (move_funding _ _ _ _ m bank) as [o F cw cv mr ms ur us room v w u s s' u' x' t'].
 pose proof (m _ sx) as X; pose proof (m _ sy) as Y; rewrite fact_rename in X,Y.
 pose proof (m _ left) as l; pose proof (m _ right) as r'; rewrite site_move in l,r'.
 pose proof (m _ lower) as E; rewrite family_move in E. sites_in L; sites_in R.
 exact (SignedSites.shifted J (q 0)(q 1)(q 2)(q 3)(q 4)(q 5)(q 6)(q 7)(q 8)(q 9)(q 10)(q 11)
   (q 12)(q 13)(q 14)(q 15)(q 16) o F mr ms ur us room v w u s s' u' x' t'
   (rn f n)(rn f k)(rn f t)(rn f x)(rn f r)(rn f y)(rn f h)(rn f a)(rn f j)(rn f b)
   h' a' j' b' (rn f price) (m _ kn) X Y l r' L R E).
Qed.

Theorem from_scopes G p n k t x r y price (bank:funding G p) (kn:derives G(Le k n))
 (st:derives G(row(p 0)(p 1)Scope[n;t])) (sr:derives G(row(p 0)(p 1)Scope[n;r]))
 (sx:derives G(row(p 0)(p 1)Shift[k;t;x])) (sy:derives G(row(p 0)(p 1)Shift[k;r;y]))
 (lower:derives G(family(sites_of p)(p 10)(p 11)price n t r)) :
 derives G(family(sites_of p)(p 15)(p 16)(p 15)(Succ n)x y).
Proof.
 eapply (Midpoint.choose G (p 0)(p 1)(p 2)(p 3)(p 4)(p 5)(p 6)n t _
   (original _ _ bank)(tables _ _ bank)(choose_raw _ _ bank)(choose_six _ _ bank)st).
 intros I f v a m first. rewrite family_move.
 pose (q:=moved f p). pose (B:=move_funding _ _ _ _ m bank).
 pose proof (m _ sr) as sc; rewrite fact_rename in sc.
 change (derives I (site (act f (sites_of p)) (rn f n) (rn f t) v a)) in first; sites_in first.
 eapply (Midpoint.choose I (q 0)(q 1)(q 2)(q 3)(q 4)(q 5)(q 6)(rn f n)(rn f r) _
   (original _ _ B)(tables _ _ B)(choose_raw _ _ B)(choose_six _ _ B)sc).
 intros J g w b l second. rewrite family_move.
 change (derives J (site (act g (sites_of q)) (rn g (rn f n)) (rn g (rn f r)) w b)) in second; sites_in second.
 change (derives I (site (sites_of q) (rn f n) (rn f t) v a)) in first.
 pose proof(l _ first) as one; rewrite site_move in one.
 pose proof(m _ sx) as X; pose proof(m _ sy) as Y; rewrite fact_rename in X,Y.
 pose proof(l _ X) as X'; pose proof(l _ Y) as Y'; rewrite fact_rename in X',Y'.
 pose proof(m _ lower) as E; rewrite family_move in E.
 pose proof(l _ E) as E'; rewrite family_move in E'.
 exact (with_sites J (moved g q) _ _ _ _ _ _ _ _ _ _ _ (move_funding _ _ _ _ l B)
   (l _ (m _ kn)) X' Y' one second E').
Qed.
Print Assumptions from_scopes.
