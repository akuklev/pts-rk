(** Open both actual erased substitutions at one conversion. Their private
    raw donors remain independent; the two Code rows share the receiver. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFormulaActions ArithmeticEquality
 ArithmeticDomainSyntax ArithmeticSourceStageSelection.
From ManuscriptPaidConversion Require Import Seed.
From ManuscriptPaidConversion Require Choice.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require RawWrites AnswerViews.
From ManuscriptPassRounds Require RoundLogic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term. Local Abbreviation env:=RoundLogic.env.
Local Abbreviation act f e:=(RoundLogic.mapped (rn f) e).
Definition before (e:env)(right:bool):=e(if right then 20 else 19).
Definition after (e:env)(right:bool):=e(if right then 18 else 17).
Record evidence G (e:env) b W R y := Evidence {
 source:derives G(model W R(Succ W)); change:derives G(RawWrites.sub W R(e 12)(e 14)(before e b)y);
 size:derives G(Le y(it 768(e 0))); selected:derives G(erases(it 1536(e 0))(e 6)(e 11)(after e b)y)
}.
Definition carry G J f e b W R y (mv:moves G J f)(h:evidence G e b W R y):
 evidence J(act f e)b(rn f W)(rn f R)(rn f y).
Proof. destruct h as [r c s er];constructor.
 - pose proof(mv _ r)as v;rewrite model_rename in v;exact v.
 - pose proof(mv _ c)as v;rewrite AnswerViews.sub_ren in v;exact v.
 - pose proof(mv _ s)as v;cbn[rename_formula]in v;rewrite ArithmeticTermTowerBounds.iterate_rename in v;exact v.
 - pose proof(mv _ er)as v;rewrite erases_ren,ArithmeticTermTowerBounds.iterate_rename in v;exact v.
Qed.
Theorem one G e b Z (h:inputs G e)
 (use:forall J f W R y,moves G J f->evidence J(act f e)b W R y->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose(t:=e(if b then 16 else 15)).
 eapply(Choice.with_substitution G(e 0)(e 5)(e 6)(e 7)(e 8)(e 9)(e 10)(e 11)(e 12)(e 13)(e 14)t(before e b)(after e b)Z
   (Seed.donor_raw _ _ h)(Seed.donor_six _ _ h)(Seed.at_cut _ _ h)(Seed.operand _ _ h)).
 - destruct b;[exact(Seed.right_source _ _ h)|exact(Seed.left_source _ _ h)].
 - destruct b;[exact(Seed.right_cut _ _ h)|exact(Seed.left_cut _ _ h)].
 - exact(Seed.destination _ _ h).
 - exact(Seed.joint _ _ h).
 - exact(Seed.depth_at _ _ 512 h).
 - destruct b;[exact(Seed.right_size _ _ h)|exact(Seed.left_size _ _ h)].
 - intros J f W R y mv m c fit code;exact(use J f W R y mv(Evidence J(act f e)b W R y m c fit code)).
Qed.
Theorem both G e Z (h:inputs G e)
 (use:forall J f Wl Rl x Wr Rr y,moves G J f->evidence J(act f e)false Wl Rl x->
     evidence J(act f e)true Wr Rr y->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(one G e false Z h);intros J f W R x mv left.
 eapply(one J(act f e)true _ (Seed.move G J f e mv h));intros I g U Q y mg right.
 pose proof(carry _ _ _ _ _ _ _ _ mg left)as l.
 pose(z:=fun i=>g(f i)).
 assert (restore:forall b A B c,evidence I(act g(act f e))b A B c->evidence I(act z e)b A B c).
 { intros b A B c [r sub fits er];constructor;[exact r| | |].
   - unfold before,RoundLogic.mapped in sub;repeat rewrite rename_term_comp in sub;exact sub.
   - unfold RoundLogic.mapped in fits;repeat rewrite rename_term_comp in fits;exact fits.
   - unfold after,RoundLogic.mapped in er;repeat rewrite rename_term_comp in er;exact er. }
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 exact(use I z(rn g W)(rn g R)(rn g x)U Q y(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg)
  (restore _ _ _ _ l)(restore _ _ _ _ right)).
Qed.
Print Assumptions both.
