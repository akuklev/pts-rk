(** Compare the fee required by the current bounded deletion interface
    with one existing pass slot. This concerns the numerical premises
    of the interface. A particular resulting proof can be much smaller. *)
From Stdlib Require Import PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticExponentLaws.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptHitCommon Require Receiver.
From ManuscriptHitReturn Require Price.
From ManuscriptHitGeneration Require Tables.
From ManuscriptHitBound Require Height.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Theorem delivery G e v (paid:derives G(Le v(Tables.seed e))):
 let s:=Height.stage e in derives G(Le(Succ(it 2048 v))(Price.width s s s)).
Proof.
 intro s. pose(fit:=transitive _ _ _ _ paid(transitive _ _ _ _ (Tables.to_stage G e)(Tables.to_width G e))).
 pose(d:=transitive _ _ _ _ fit(ArithmeticTermTowerBounds.increasing 1026 G(Tables.width e))).
 pose(inc:=transitive _ _ _ _ d(ManuscriptHitCommon.Receiver.raw_width(Price.old G s s s))).
 eapply transitive;[apply ArithmeticExponentLaws.lower|].
 change(derives G(Le(it 2049 v)(it 256(it 4226(Price.donor s s s))))).
 rewrite <-(ArithmeticTermTowerBounds.iterate_add 256 4226).
 eapply transitive;[exact(ArithmeticTermTowerBounds.height_monotone 2049 (256+4226) ltac:(apply Nat.leb_le;reflexivity) G v)|].
 apply ArithmeticTermTowerBounds.monotone,inc.
Qed.
Print Assumptions delivery.
