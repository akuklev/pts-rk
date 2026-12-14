(** Reconstruct scope and the serialised code of an actual substitution
    result in the fixed checker before building a weak beta step. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticScopeSerialization
 ArithmeticSerializationBounds ArithmeticModelCarrier ArithmeticDevelopedReadFieldBounds ArithmeticDevelopedCompactPackage ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedReadTreeScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation it:=iterate. Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation lim:=ArithmeticSerializationBounds.limit. Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation scope K n t:=(fact(syntax_table K)(Succ(syntax_bound K))Scope[n;t]).
Local Abbreviation code K t:=(fact(syntax_table K)(Succ(syntax_bound K))Code[t]).
Local Opaque iterate.
Lemma serialize_room G v:derives G(Le(lim(it 327 v))(it 850 v)).
Proof.
 pose proof(ArithmeticDevelopedReadFieldBounds.expression (lim(Var 0)) G (fun _=>it 327 v)(it 325 v)(fun _=>reflexive _ _))as cap.
 rewrite ArithmeticSerializationBounds.limit_subst in cap.
 change(derives G(Le(lim(it 327 v))(it(ArithmeticDevelopedReadFieldBounds.depth(lim(Var 0)))(it 327 v))))in cap.
 rewrite <-iterate_add in cap;eapply transitive;[exact cap|apply height_monotone;vm_compute;lia].
Qed.
Theorem both G K v n t (mk:derives G(conditions K))(fund:derives G(paid v K))(scope0:sc G n t)
 (nn:derives G(Le n(it 174 v)))(small:derives G(Le t(it 174 v))):derives G(And(scope K n t)(code K t)).
Proof.
 eapply(ArithmeticProjectedRawInput.fresh G(it 327 v));intros J f R more mr;rewrite iterate_rename in mr.
 cbn[rename_formula];rewrite !fact_rename.
 pose proof(more _ mk)as m;rewrite conditions_rename in m.
 pose proof(more _ fund)as cash;rewrite ArithmeticDevelopedCompactPackage.funded_ren in cash.
 pose proof(more _ nn)as nn0;cbn[rename_formula]in nn0;rewrite iterate_rename in nn0.
 pose proof(more _ small)as ts;cbn[rename_formula]in ts;rewrite iterate_rename in ts.
 pose(z:=rn f v);pose(P:=rename_parameters f K).
 assert(scoped:derives J(fact R(Succ(it 327 z))Scope[rn f n;rn f t])).
 { eapply(ArithmeticProjectedRawInput.small J _ _ _ _ (it 174 z)mr(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more scope0)
   (successor_right _ _ _ nn0)(successor_right _ _ _ ts)).
   eapply transitive;[apply ArithmeticProjectedRawInput.low_cost|rewrite <-iterate_add;apply height_monotone;lia]. }
 apply and_intro.
 - eapply(ArithmeticModelCarrier.original_fact J _ (syntax_bound P)R(syntax_table P)Scope _ _ mr(original_model _ _ m)scoped).
   Unshelve. eapply transitive;[apply(height_monotone 327 850);lia|exact(and_left _ _ _ cash)].
 - exact(ArithmeticScopeSerialization.scope_code J _ R(syntax_bound P)(syntax_table P)_ _ mr(original_model _ _ m)
   (transitive _ _ _ _ (serialize_room J z)(and_left _ _ _ cash))scoped).
Qed.
End ArithmeticDevelopedReadTreeScope.
Print Assumptions ArithmeticDevelopedReadTreeScope.both.
