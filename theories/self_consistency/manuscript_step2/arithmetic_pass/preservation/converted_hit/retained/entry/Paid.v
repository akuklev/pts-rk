(** Install the chosen parent using only the selected child's height reserve.
    The existing request pays for all three visible parent wires. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptDeletionWalk Require Services.
From ManuscriptRetainedEntry Require Parent View.
From ManuscriptRetainedPrice Require Shell.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation Q:=Double.ceiling.
Lemma storage G h:le G(Q(Shell.height h))(it 32 h).
Proof.
 pose(bound:=ArithmeticTermTowerBounds.expression_bound (Q(Shell.height(Var 0))) G(fun _=>h)h(fun _=>reflexive _ _)).
 exact(transitive _ _ _ _ bound(ArithmeticTermTowerBounds.height_monotone 19 32 ltac:(lia) G h)).
Qed.
Theorem resident G p a w t q h (site:View.data G p a w t)(row:derives G(Parent.child p a w t q))
 (window:le G(p 20)(p 21))(chosen:le G q(Q h))(reserve:le G h(p 21)):
 derives G(Parent.result p a w t q).
Proof.
 pose(packet:=View.parent site);destruct packet as [[[[env0 req]r]old]fits].
 pose(sizes:=and_left _ _ _(and_left _ _ _ req)).
 pose(cover:=transitive _ _ _ _ window(ArithmeticTermTowerBounds.increasing 2 G(p 21))).
 pose(ep:=fun v (small:le G v(p 20))=>transitive _ _ _ _ small cover).
 pose(ch:=transitive _ _ _ _ chosen(Double.mono _ _ _ reserve)).
 pose(price:=Shell.charge G a w t q(p 21)(View.shape(View.observed site))
  (ep _ (and_left _ _ _(and_right _ _ _ sizes)))
  (ep _ (and_left _ _ _(and_right _ _ _(and_right _ _ _ sizes))))
  (ep _ (and_right _ _ _(and_right _ _ _(and_right _ _ _ sizes))))ch).
 exact(Parent.write G p a w t q site row(transitive _ _ _ _ price
  (transitive _ _ _ _ (storage G(p 21))(Services.receiver _ p 8 _ eq_refl env0)))).
Qed.
Print Assumptions resident.
