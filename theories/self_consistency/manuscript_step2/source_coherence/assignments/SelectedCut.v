(** At an arbitrary cutoff the input, body and result each have an
    independently selected source translation and Church erasure. Recover
    the raw substitution on precisely those three erased terms. *)
From Stdlib Require Import List.
From ManuscriptFixedSubstitute Require Endpoint Prices.
From ManuscriptUntaggedEquality Require Midpoint Sites TranslatedCut CommonOutputs.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticCallArguments ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation rn := rename_term.

Theorem selected G Q O Tag W R V H z U P n k u t x ut tt xt w a b
 (e:=Midpoint.sites Q Tag W R V H)
 (src:derives G(model Q O(Succ Q))) (tables:derives G(Sites.tables e))
 (dst:derives G(model U P(Succ U))) (fee:derives G(Le(Midpoint.fee Q)W))
 (vw:derives G(Le V z)) (rw:derives G(Le W z))
 (room:derives G(Le(ArithmeticTermTowerBounds.iterate Prices.raw z)U))
 (kn:derives G(Le k n)) (scope:derives G(row Q O Scope[n;u]))
 (cut:derives G(row Q O Substitute[k;u;t;x]))
 (arg:derives G(Sites.site e n u ut w)) (body:derives G(Sites.site e (Succ n) t tt a))
 (out:derives G(Sites.site e n x xt b)) :
 derives G(row U P Substitute[k;w;a;b]).
Proof.
 pose (raw:=and_left _ _ _ (and_right _ _ _ tables)).
 pose (six:=and_right _ _ _ (and_right _ _ _ tables)).
 pose (full:=TranslatedCut.from_rows G Q O Tag W R n k u t x ut tt xt src (and_left _ _ _ tables) raw fee
   scope cut (and_left _ _ _ arg) (and_left _ _ _ body) (and_left _ _ _ out)).
 eapply (Endpoint.construct G z V H W R n k ut w tt a xt _ vw rw raw six kn
   (and_left _ _ _ (and_right _ _ _ arg)) (and_left _ _ _ (and_right _ _ _ body)) full).
 intros J f F L y m middle joint paid action result. rewrite fact_rename.
 pose proof (m _ raw) as old; pose proof (m _ dst) as target; rewrite model_rename in old,target.
 pose proof (m _ six) as known; rewrite TypingViews.model_ren in known.
 pose proof (m _ (and_left _ _ _ (and_right _ _ _ out))) as chosen; rewrite fact_rename in chosen.
 pose proof (m _ room) as fits; cbn [rename_formula] in fits; rewrite ArithmeticTermTowerBounds.iterate_rename in fits.
 pose (same:=CommonOutputs.erasure _ _ _ _ _ _ _ _ _ _ _ _ _ _ middle joint old known result chosen).
 eapply ArithmeticCallArguments.four_equal; [apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact same|].
 exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ fits middle target action).
Qed.
Print Assumptions selected.
