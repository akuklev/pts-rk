(** Compare the literal private workspace in the former donor-first lambda
    interface against the physical pass slot. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticExponentLaws ArithmeticDiscreteOrder.
From ManuscriptOperandWalk Require Endpoint.
From ManuscriptRoundPropagation Require Room.
From ManuscriptDeletionWalk Require LambdaRule.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G a b:=(derives G(Le a b)).
Theorem overdraw G v b (fee:le G(it 512 v)b):le G(Succ(Room.raw v))(Endpoint.width b).
Proof.
 change(le G(Succ(Room.raw v))(it 832(Endpoint.budget b))).
 eapply transitive;[|apply ArithmeticTermTowerBounds.monotone;exact(transitive _ _ _ _ fee(Endpoint.floor G b))].
 rewrite <-ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[apply ArithmeticExponentLaws.lower|].
 change(le G(it 1281 v)(it(832+512)v));apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Theorem donor G p a w t d v (old:LambdaRule.entry G p a w t d)
 (compact:le G(it 512 v)(d 0))(slot:le G(p 12)(Room.raw v)):derives G Bot.
Proof.
 pose(floor:=transitive _ _ _ _ compact(LambdaRule.source_room _ _ _ _ _ _ old)).
 pose(bound:=transitive _ _ _ _ (overdraw _ _ _ floor)(transitive _ _ _ _(LambdaRule.raw_room _ _ _ _ _ _ old)slot)).
 exact(imp_elim _ _ _ (ArithmeticDiscreteOrder.successor_impossible G(Room.raw v))bound).
Qed.
Print Assumptions overdraw.
Print Assumptions donor.
