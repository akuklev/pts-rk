(** Shift a signed comparison between independently selected erasures of
    original classifiers. The proof code is chosen by signed Shift. *)
From Stdlib Require Import List.
From ManuscriptSourceAssignments Require SelectedShift.
From ManuscriptSignedShift Require Allocated Schedule ShiftFrame.
From ManuscriptErasureShift Require Carrier.
From ManuscriptSourceCoherence Require UntaggedRows.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptUntaggedEquality Require Import Sites.
From ManuscriptUntaggedEquality Require StageShare Family Midpoint.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation rn := rename_term.

Theorem transport G S K W R z U P T L n k a b x y price
 (raw : derives G (model W R (Succ W))) (old : derives G (TypingProgram.model S R (Succ W) K))
 (dst : derives G (model U P (Succ U))) (new : derives G (TypingProgram.model T P (Succ U) L))
 (sw : derives G (Le S z)) (rw : derives G (Le W z))
 (ru : derives G (Le (Schedule.receiver z) U)) (rt : derives G (Le (Schedule.receiver z) T))
 (kn : derives G (Le k n)) (left : derives G (row W R Shift [k;a;x])) (right : derives G (row W R Shift [k;b;y]))
 (equation : derives G (answer S K price n a b)) :
 derives G (answer T L T (Succ n) x y).
Proof.
 eapply Sites.take; [exact equation|]. intros J f p m paid h. rewrite answer_ren.
 pose proof (m _ raw) as base; pose proof (m _ dst) as endraw; rewrite model_rename in base,endraw.
 pose proof (m _ old) as src; pose proof (m _ new) as endmodel; rewrite TypingViews.model_ren in src,endmodel.
 pose proof (m _ left) as l; pose proof (m _ right) as r; rewrite fact_rename in l,r.
 pose proof (m _ ru) as ur; pose proof (m _ rt) as tr; cbn[rename_formula] in ur,tr.
 unfold Schedule.receiver,Schedule.shifts,Schedule.middle in ur,tr; rewrite !ArithmeticTermTowerBounds.iterate_rename in ur,tr.
 pose (result := ManuscriptSignedShift.Allocated.at_receiver J (rn f S) (rn f K) (rn f W) (rn f R) (rn f z)
   (rn f U) (rn f P) (rn f T) (rn f L) true (rn f n) p (rn f a) (rn f b) (rn f k) (rn f x) (rn f y)
   (m _ sw) (m _ rw) ur tr base src endraw endmodel (m _ kn) h l r).
 exact (StageShare.rebase J (rn f U) (rn f P) (rn f T) (rn f L) (rn f U) (rn f P) (rn f T) (rn f L)
   (Succ (rn f n)) (rn f x) (rn f y) (ShiftFrame.bound p) endraw endraw endmodel endmodel (reflexive _ _) (reflexive _ _) result).
Qed.

Section Sites.
Variables (G : list formula) (Q O Tag W R V H z U P S K z' X F T L : term).
Let e := Midpoint.sites Q Tag W R V H.
Context (original : derives G (model Q O (Succ Q))) (tables : derives G (Sites.tables e))
 (middle : derives G (model U P (Succ U))) (six : derives G (TypingProgram.model S P (Succ U) K))
 (last : derives G (model X F (Succ X))) (out : derives G (TypingProgram.model T F (Succ X) L))
 (room : derives G (Le (Workspace.price (UntaggedRows.width Q)) W))
 (v : derives G (Le V z)) (w : derives G (Le W z))
 (u : derives G (Le (Carrier.receiver z) U)) (s : derives G (Le (Carrier.receiver z) S))
 (s' : derives G (Le S z')) (u' : derives G (Le U z'))
 (x' : derives G (Le (Schedule.receiver z') X)) (t' : derives G (Le (Schedule.receiver z') T)).
Theorem shifted n k t x r y h a j b h' a' j' b' p
 (kn : derives G (Le k n)) (sx : derives G (row Q O Shift [k;t;x])) (sy : derives G (row Q O Shift [k;r;y]))
 (left : derives G (site e n t h a)) (right : derives G (site e n r j b))
 (upper_left : derives G (site e (Succ n) x h' a')) (upper_right : derives G (site e (Succ n) y j' b'))
 (lower : derives G (Family.family e S K p n t r)) : derives G (answer T L T (Succ n) a' b').
Proof.
 pose (move := SelectedShift.selected G Q O Tag W R V H z U P S K n k).
 eapply (transport G S K U P z' X F T L n k a b a' b' p middle six last out s' u' x' t' kn).
 - exact (move t x h h' a a' original tables middle six room v w u s kn sx left upper_left).
 - exact (move r y j j' b b' original tables middle six room v w u s kn sy right upper_right).
 - exact (Family.specialize _ _ _ _ _ _ _ _ _ _ _ _ lower left right).
Qed.
End Sites.
Print Assumptions transport.
Print Assumptions shifted.
