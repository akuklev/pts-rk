(** Reconstruct the substitution in a small carrier and recover the original
    ReadN script in the designated checker. Its source tables may be arbitrarily
    large. Only the fields of the physical call and its script are priced. *)
From Stdlib Require Import Lists.List Lia.
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice ArithmeticProjectedBinderHeight ArithmeticProjectedRawInput ArithmeticReadbackRecoveryBounds
 ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticSubstitutionCrossModel ArithmeticModelCarrier ArithmeticNeutralClassifierReadback ArithmeticUniformReadbackRecovery.
Module ArithmeticFusedPaidReadReturn.
Set Default Proof Mode "Classic".
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation dst:=ArithmeticReadbackRecoveryBounds.destination. Local Abbreviation aux:=ArithmeticReadbackRecoveryBounds.normal.
Local Abbreviation sub P a t z:=(fact(syntax_table P)(Succ(syntax_bound P)) Substitute [Zero;a;t;z]).
Local Abbreviation pair P:=(ArithmeticNeutralClassifierReadback.pair(syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Opaque iterate.
Lemma original_height : height (dst (Var 0)(Var 1))<=164.
Proof. ltac2:(lazy_match! goal with [|-height ?t<=_]=>let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in rewrite $p;ltac1:(lia) end). Qed.
Lemma normal_height : height (aux (Var 0)(Var 1))<=164.
Proof. ltac2:(lazy_match! goal with [|-height ?t<=_]=>let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in rewrite $p;ltac1:(lia) end). Qed.

Lemma raw_at G W R M v n a t z (mr:derives G(model W R(Succ W)))(mm:derives G(conditions M))
 (sa:sc G n a)(st:sc G(Succ n)t)(nn:derives G(Le n v))(aa:derives G(Le a v))(tt0:derives G(Le t v))
 (bs:derives G(Le(iterate 153 v)(syntax_bound M)))(r:derives G(fact R(Succ W)Substitute[Zero;a;t;z])):
 derives G(And(Le z(iterate 153 v))(sub M a t z)).
Proof.
 eapply (ArithmeticProjectedRawInput.observe G v n Zero a t _ sa st (zero _ _) nn aa tt0).
 intros J f y m point;cbn [rename_formula];rewrite iterate_rename,fact_rename.
 pose proof(m _ mr)as mr1;rewrite model_rename in mr1. pose proof(m _ r)as r1;rewrite fact_rename in r1.
 pose proof(m _ mm)as mm1;rewrite conditions_rename in mm1.
 pose proof(m _ bs)as bs1;cbn [rename_formula] in bs1;rewrite iterate_rename in bs1.
 pose(my:=ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ point).
 pose(sub0:=ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ point).
 pose(e:=ArithmeticSubstitutionCrossModel.unique J _ _ _ _ Zero (rn f a)(rn f t)y(rn f z)my mr1 sub0 r1).
 apply and_intro.
 - eapply left_equality;[exact e|exact(ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ point)].
 - pose(pr:=ArithmeticModelCarrier.original_fact J _ _ _ _ Substitute _ bs1 my (original_model _ _ mm1) sub0).
   eapply ArithmeticFactTransport.transport;[|exact pr];repeat first[split|apply eq_reflexivity|exact e|exact tt].
Qed.

Lemma recover G P M X n t d u (mp:derives G(conditions P))(mm:derives G(conditions M))
 (bs:derives G(Le(iterate 164 X)(syntax_bound M)))(bn:derives G(Le(iterate 164 X)(normal_bound M)))
 (nn:derives G(Le n X))(tt0:derives G(Le t X))(dd:derives G(Le d X))(uu:derives G(Le u X))
 (r:derives G(ArithmeticNormalizedFacts.fact(normal_table P)(Succ(normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;t;d;u])):
 derives G(ArithmeticNormalizedFacts.fact(normal_table M)(Succ(normal_bound M)) ArithmeticNormalizedProgram.ReadN [n;t;d;u]).
Proof.
 eapply (ArithmeticUniformReadbackRecovery.recover G _ _ _ _ X d _ _ _ _ true n t d u
   (original_model _ _ mp)(normal_model _ _ mp)(original_model _ _ mm)(normal_model _ _ mm));
 [| |exact r|exact nn|exact tt0|apply reflexive|exact uu].
 - eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticReadbackRecoveryBounds.destination_subst eq_refl);[apply reflexive|exact dd]|].
   eapply transitive;[apply height_monotone;exact original_height|exact bs].
 - eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticReadbackRecoveryBounds.normal_subst eq_refl);[apply reflexive|exact dd]|].
   eapply transitive;[apply height_monotone;exact normal_height|exact bn].
Qed.

Theorem at_script G P M v X n a t u z d (mp:derives G(conditions P))(mm:derives G(conditions M))
 (sa:sc G n a)(st:sc G(Succ n)t)(nn:derives G(Le n v))(aa:derives G(Le a v))(tt0:derives G(Le t v))
 (start:derives G(Le(iterate 153 v)X))(uu:derives G(Le u X))(dd:derives G(Le d X))
 (bs:derives G(Le(iterate 164 X)(syntax_bound M)))(bn:derives G(Le(iterate 164 X)(normal_bound M)))
 (paid:derives G(pair P n a t u z d)):derives G(And(Le z(iterate 153 v))(pair M n a t u z d)).
Proof.
 pose(room:=transitive _ _ _ _ start (transitive _ _ _ _ (increasing 164 G X)bs)).
 pose(value:=raw_at G (syntax_bound P)(syntax_table P)M v n a t z(original_model _ _ mp)mm sa st nn aa tt0 room(and_left _ _ _ paid)).
 apply and_intro;[exact(and_left _ _ _ value)|apply and_intro;[exact(and_right _ _ _ value)|]].
 eapply (recover G P M X n z d u mp mm bs bn);[eapply transitive;[exact nn|eapply transitive;[apply increasing|exact start]]|
   eapply transitive;[exact(and_left _ _ _ value)|exact start]|exact dd|exact uu|exact(and_right _ _ _ paid)].
Qed.
End ArithmeticFusedPaidReadReturn.
Print Assumptions ArithmeticFusedPaidReadReturn.raw_at.
Print Assumptions ArithmeticFusedPaidReadReturn.at_script.
