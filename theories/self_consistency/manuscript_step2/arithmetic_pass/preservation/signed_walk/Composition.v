(** Join bounded child witnesses without exporting a midpoint or allocating
    at a new width. The global envelope stays indexed by the source key. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticContextInsertionSyntax.
From ManuscriptPassSignedWalk Require Import Frame.
From ManuscriptPassSignedCut Require Import PaidStep SignedJoins.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptPassRounds Require RoundLogic.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f e:=(RoundLogic.mapped (rn f) e).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition receiver G e (h:derives G(services e)) : derives G(TypingProgram.model (e 7) (e 6) (Succ(e 5)) (e 8)).
Proof. unfold services in h;field h. Defined.
Definition room G e (h:derives G(services e)) : derives G(Le (Workspace.price (cap (e 0) (e 9))) (e 7)).
Proof. unfold services in h;field h. Defined.
Definition top G e (h:derives G (services e)) : derives G (Le (e 1) (e 9)).
Proof. unfold services in h;field h. Defined.

Definition swap (reverse:bool) x y:term:=if reverse then y else x.
Lemma unary G (e:RoundLogic.env) rev n key x y (h:derives G (services e))
 (nb:derives G (Le n (e 0))) (xb:derives G (Le x (e 0))) (yb:derives G (Le y (e 0)))
 (within:derives G (Le key (e 9))) (p:derives G (answer e rev n key x y)):
 derives G (answer e true n (unary (SignedJoins.wrap_tag rev) key) (swap rev x y) (swap rev y x)).
Proof.
 eapply (PaidStep.read _ _ _ _ _ _ _ _ _ _ p);intros J f d mv bill row.
 rewrite answer_ren,ArithmeticArgumentPruning.unary_rename;pose proof(mv _ h)as fixed;rewrite services_ren in fixed.
 destruct rev.
 - exact (SignedJoins.unary_row J true _ _ _ _ _ _ _ _ _ _ _ (receiver _ _ fixed) (room _ _ fixed)
     (mv _ nb) (mv _ xb) (mv _ yb) (mv _ within) bill row).
 - exact (SignedJoins.unary_row J false _ _ _ _ _ _ _ _ _ _ _ (receiver _ _ fixed) (room _ _ fixed)
     (mv _ nb) (mv _ xb) (mv _ yb) (mv _ within) bill row).
Qed.
Local Lemma append G (e:RoundLogic.env) n left right x m y d (h:derives G (services e))
 (nb:derives G (Le n (e 0))) (xb:derives G (Le x (e 0))) (mb:derives G (Le m (e 0))) (yb:derives G (Le y (e 0)))
 (lb:derives G (Le left (e 9))) (rb:derives G (Le right (e 9))) (fd:derives G (funds (e 0) left d))
 (l:derives G (fact (e 8) (Succ (e 7)) Tree [n;d;x;m])) (r:derives G (answer e true n right m y)):
 derives G (answer e true n (binary ETrans left right) x y).
Proof.
 eapply (PaidStep.read _ _ _ _ _ _ _ _ _ _ r);intros J f j mv fj rhs;rewrite answer_ren,ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ h) as fixed;rewrite services_ren in fixed.
 pose proof (mv _ fd) as f1;rewrite fund_ren in f1.
 pose proof (mv _ l) as l1;rewrite fact_rename in l1.
 exact (SignedJoins.trans_rows J _ _ _ _ _ _ _ _ _ _ _ _ _ _ (receiver _ _ fixed) (room _ _ fixed)
   (mv _ nb) (mv _ xb) (mv _ mb) (mv _ yb) (mv _ lb) (mv _ rb) f1 fj l1 rhs).
Qed.
Theorem trans G (e:RoundLogic.env) n left right x m y (h:derives G (services e))
 (nb:derives G (Le n (e 0))) (xb:derives G (Le x (e 0))) (mb:derives G (Le m (e 0))) (yb:derives G (Le y (e 0)))
 (lb:derives G (Le left (e 9))) (rb:derives G (Le right (e 9)))
 (l:derives G (answer e true n left x m)) (r:derives G (answer e true n right m y)):
 derives G (answer e true n (binary ETrans left right) x y).
Proof.
 eapply (PaidStep.read _ _ _ _ _ _ _ _ _ _ l);intros J f d mv fd lhs;rewrite answer_ren,ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ h) as fixed;rewrite services_ren in fixed. pose proof (mv _ r) as second;rewrite answer_ren in second.
 exact (append J _ _ _ _ _ _ _ _ fixed (mv _ nb) (mv _ xb) (mv _ mb) (mv _ yb) (mv _ lb) (mv _ rb) fd lhs second).
Qed.
Print Assumptions trans.
