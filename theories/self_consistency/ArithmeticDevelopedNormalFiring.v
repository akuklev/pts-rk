(** If the first sweep has a normal result, it is the final
    lambda-returning sweep. This also covers suffixes crossing binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerFacts ArithmeticRankedNormalCap ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticUniformStampObservers ArithmeticDevelopedObservedNode ArithmeticDevelopedZeroOriginPath
 ArithmeticDevelopedFirstFiring ArithmeticDevelopedQueryPath ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedPathInvariant ArithmeticDevelopedOffsetContractum
 ArithmeticLiftedPassStorage ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopyHead ArithmeticSourceModelWitnesses
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedNormalFiring.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation path:=ArithmeticDevelopedQueryPath.path.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation edge:=ArithmeticLiftedPassRows.edge. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation now:=ArithmeticDevelopedObservedNode.now. Local Abbreviation bank:=ArithmeticUniformStampObservers.models.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation ps:=ArithmeticUniformRankedNodes.pars. Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation recorded:=ArithmeticDevelopedFirstFiring.recorded. Local Ltac lift m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;exact v.
Lemma excludes G M p q n t l m u a y b (mm:derives G(conditions M))(normal:derives G(nf M n t))(pt:derives G(now p n t l))
 (mp:derives G(bank p))(r:derives G(ready p q))(dst:bounds G p m u a)(after:derives G(path p(key n t l)(key m u a)))
 (step:derives G(edge p m u a y b))(non:derives G(Not(shape true u)))(lam:derives G(shape true y)):derives G Bot.
Proof.
 eapply(ArithmeticDevelopedObservedNode.open_node G p n t l Bot pt);intros J f d g h more row.
 pose(P:=rr f p). pose proof(more _ mp)as md;rewrite ArithmeticUniformStampObservers.models_ren in md.
 pose(mk:=and_left _ _ _ (and_right _ _ _ md)).
 assert(z:derives J(ArithmeticRankedRedexCases.entry(ps P)Zero(rn f n)(rn f t)(rn f l)g h)).
 { eapply ArithmeticRankedNormalCap.lower;[exact mk|apply normal_model;lift more mm conditions_rename|exact row|apply or_left;lift more normal ArithmeticHereditaryNormalSyntax.normal_rename|apply zero]. }
 pose(field:=ArithmeticRankedCompactRows.field J(ps P)Zero(rn f n)(rn f t)(rn f l)g h).
 eapply(ArithmeticDevelopedZeroOriginPath.excludes J P(rr f q)(rank P)(P 3)(Succ(P 1))(P 4)(rn f n)(rn f t)(rn f l)g h(rn f m)(rn f u)(rn f a)(rn f y)(rn f b)
 mk z md ltac:(lift more r ArithmeticLiftedPassStorage.ready_ren)).
 - repeat split;first[exact(field 1 z)|exact(field 2 z)|exact(field 3 z)].
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more dst).
 - pose proof(more _ after)as reach;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in reach;exact reach.
 - lift more step ArithmeticLiftedPassInvariant.graph_ren.
 - pose proof(more _ non)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no;exact no.
 - lift more lam ArithmeticFusedOccurrenceCopyHead.shape_ren.
Qed.
Theorem at_first G M p q n t l v b m u a y c (mm:derives G(conditions M))(nf0:derives G(nf M n v))
 (mp:derives G(bank p))(r:derives G(ready p q))(dst:bounds G p m u a)(tail0:recorded G p n t l v b m u a y c)
 (step:derives G(edge p m u a y c))(non:derives G(Not(shape true u)))(lam:derives G(shape true y)):
 derives G(And(Eq(key n t l)(key m u a))(Eq(key n v b)(key m y c))).
Proof.
 destruct tail0 as [[before after]|[pt route]];[apply and_intro;assumption|].
 apply false_elim;exact(excludes G M p q n v b m u a y c mm nf0 pt mp r dst route step non lam).
Qed.
End ArithmeticDevelopedNormalFiring.
Print Assumptions ArithmeticDevelopedNormalFiring.at_first.
