(** Inspect the generated packet once. Both the selected typing rows and the
    application-domain witness refer to its actual body certificate. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticDomainSyntax
 ArithmeticEquality ArithmeticSourceStageSelection.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptHitCommon Require Receiver.
From ManuscriptPricedFire Require Frame Exposure Selected.
From ManuscriptPricedOneConversion Require Pinned.
From ManuscriptRetainedOperatorFire Require Witness.
From ManuscriptRetainedOperatorRule Require Firing.
From ManuscriptRetainedOperator Require Ends.
From ManuscriptApplicationDomain Require Domain.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Theorem with_rows G e a t d W P H K M k Z (site:ManuscriptPricedFire.Frame.input G e a t)
 (head:Exposure.exposed G t d) (world:Receiver.worlds G W P H K)
 (room:derives G (Le (Exposure.width e a) W)) (ends:derives G (Ends.at_ M (t 11) k))
 (good:derives G (Domain.good M k))
 (use:forall J f, TypingViews.moves G J f -> forall v,
   derives J (Selected.packet (act f e) (act f a) (act f t) (act f d)
                              (rn f W) (rn f H) (rn f K) v) ->
   derives J (Domain.good (rn f M) (v 3)) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
 pose (got:=ManuscriptRetainedOperatorRule.Firing.generate _ _ _ _ _ _ _ _ _ _ _ site head world room ends).
 eapply (Witness.read _ _ _ _ _ _ _ _ _ got); intros J f m B cap packet.
 eapply (ManuscriptPricedOneConversion.Pinned.read _ _ _ _ _ _ _ _ _ _ _ packet); intros I g mv v rows key family.
 pose (both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv).
 rewrite ArithmeticDomainSyntax.rename_formula_comp; apply (use I _ both v).
 - change (derives I (Selected.packet (act g (act f e)) (act g (act f a))
      (act g (act f t)) (act g (act f d)) (rn g (rn f W)) (rn g (rn f H)) (rn g (rn f K)) v)) in rows.
   unfold Selected.packet,Exposure.rows,ManuscriptPricedGeneration.Result.args,
     Exposure.source,Exposure.call,Principal.data,AtApplication.pool,
     Heights.pool,mapped,fields in rows |- *.
   cbn [List.nth] in rows |- *.
   rewrite !rename_term_comp in rows; exact rows.
 - pose proof (both _ good) as valid; rewrite Domain.good_ren in valid.
   rewrite rename_term_comp in key.
   exact (Domain.transport _ _ _ _ (symmetry _ _ _ key) valid).
Qed.
Print Assumptions with_rows.
