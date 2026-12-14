(** Renaming a classifier at actual selected sites. Both the zero-ranked
    syntax and its Church erasure may be chosen independently at either end. *)
From Stdlib Require Import List.
From ManuscriptSourceCoherence Require Untagged UntaggedRows UntaggedShift UntaggedFunction UntaggedView
 ShiftPacket SubstituteState.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptErasureShift Require Allocated Carrier.
From ManuscriptUntaggedEquality Require Sites Midpoint CommonOutputs.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallArguments ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation rn := rename_term.

Lemma translated G Q O Tag W R k x y t v
 (raw : derives G (model Q O (Succ Q))) (tags : derives G (Untagged.table (UntaggedRows.width Q) Tag))
 (work : derives G (model W R (Succ W))) (space : derives G (Le (Workspace.price (UntaggedRows.width Q)) W))
 (input : derives G (row Q O Shift [k;x;y]))
 (left : derives G (Untagged.row (UntaggedRows.width Q) Tag x t))
 (right : derives G (Untagged.row (UntaggedRows.width Q) Tag y v)) :
 derives G (row W R Shift [k;t;v]).
Proof.
 eapply ShiftPacket.take; [exact (UntaggedShift.from_shift _ _ _ _ _ _ _ _ _ raw tags work space input)|].
 intros J f a b move first last edge. rewrite fact_rename.
 pose proof (move _ tags) as tag; rewrite UntaggedView.table_ren, SubstituteState.width_ren in tag.
 pose proof (move _ left) as l; pose proof (move _ right) as r.
 rewrite UntaggedView.row_ren, SubstituteState.width_ren in l,r.
 eapply ArithmeticCallArguments.three_equal; [apply eq_reflexivity| | |exact edge].
 - exact (UntaggedFunction.unique _ _ _ _ _ _ _ _ tag tag (and_left _ _ _ first) l).
 - exact (UntaggedFunction.unique _ _ _ _ _ _ _ _ tag tag (and_left _ _ _ last) r).
Qed.

Theorem selected G Q O Tag W R V H z U P T L n k x y t v a b
 (e := Midpoint.sites Q Tag W R V H)
 (orig : derives G (model Q O (Succ Q))) (tables : derives G (Sites.tables e))
 (dst : derives G (model U P (Succ U))) (six : derives G (TypingProgram.model T P (Succ U) L))
 (room : derives G (Le (Workspace.price (UntaggedRows.width Q)) W))
 (sw : derives G (Le V z)) (rw : derives G (Le W z))
 (large_raw : derives G (Le (Carrier.receiver z) U)) (large_six : derives G (Le (Carrier.receiver z) T))
 (inside : derives G (Le k n)) (edge : derives G (row Q O Shift [k;x;y]))
 (lower : derives G (Sites.site e n x t a)) (upper : derives G (Sites.site e (Succ n) y v b)) :
 derives G (row U P Shift [k;a;b]).
Proof.
 pose (tags := and_left _ _ _ tables).
 pose (raw := and_left _ _ _ (and_right _ _ _ tables)).
 pose (old := and_right _ _ _ (and_right _ _ _ tables)).
 pose (full := translated G Q O Tag W R k x y t v orig tags raw room edge
   (and_left _ _ _ lower) (and_left _ _ _ upper)).
 pose (computed := Allocated.at_receiver G V H W R z U P T L n k t a v sw rw large_raw large_six raw old dst six
   inside (and_left _ _ _ (and_right _ _ _ lower)) full).
 eapply ex_elim; [exact computed|].
 match goal with |- derives (?F::?J) _ => pose (m := ArithmeticSourceModelWitnesses.under_binder G F);
   pose (both := and_right _ _ _ (here J F)) end.
 pose proof (m _ dst) as D; pose proof (m _ raw) as O'; rewrite model_rename in D,O'.
 pose proof (m _ six) as S; pose proof (m _ old) as H'; rewrite TypingViews.model_ren in S,H'.
 pose proof (m _ (and_left _ _ _ (and_right _ _ _ upper))) as C; rewrite fact_rename in C.
 pose (same := CommonOutputs.erasure _ _ _ _ _ _ _ _ _ _ _ _ _ _ D S O' H' (and_right _ _ _ both) C).
 unfold shift_formula; rewrite fact_rename.
 eapply ArithmeticCallArguments.three_equal; [apply eq_reflexivity|apply eq_reflexivity|exact same|exact (and_left _ _ _ both)].
Qed.
Print Assumptions translated.
Print Assumptions selected.
