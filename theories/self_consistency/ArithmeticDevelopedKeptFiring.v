(** At a kept application on the way to a lambda-returning firing, a
    variable-headed operator is impossible even if its sibling reduces.
    Two normal children also rule out that frame at any later offset. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticBinaryConstructors
 ArithmeticWorkerBodyParallelProgram ArithmeticLiftedPassFunctionality ArithmeticLiftedPassProgram ArithmeticUniformStampObservers ArithmeticLiftedPassStorage ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineGenerated ArithmeticFusedOccurrenceCopySpineDemand
 ArithmeticDevelopedFirstFiring ArithmeticDevelopedNormalFiring ArithmeticDevelopedInertPath ArithmeticDevelopedPathInvariant ArithmeticDevelopedObservedNode ArithmeticDevelopedQueryPath
 ArithmeticDevelopedRigidReturn ArithmeticDevelopedOffsetContractum ArithmeticRankedCompactRows ArithmeticUniformRankedNodes
 ArithmeticTypedModelSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalOperations ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer
 ArithmeticFusedZeroSelection ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedKeptFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation app:=(binary TApp). Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation tail0:=ArithmeticDevelopedFirstFiring.recorded. Local Abbreviation edge:=ArithmeticLiftedPassRows.edge.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation bank:=ArithmeticUniformStampObservers.models.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation size:=ArithmeticFusedOccurrenceCopySpineDemand.carrier.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation rigid:=ArithmeticWorkerBodyParallelProgram.rigid.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.

Lemma direct G n v b m y c f x (kept:derives G(Eq(app f x)v))(same:derives G(Eq(key n v b)(key m y c)))(lam:derives G(shape true y)):derives G Bot.
Proof.
 pose(eq0:=ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ same)).
 eapply imp_elim;[eapply(ArithmeticDevelopedRigidReturn.not_lambda G TApp _ y);[discriminate|apply symmetry;eapply transitivity;[exact kept|exact eq0]]|exact lam].
Qed.

Lemma observed_bounds G p n v b (pt:derives G(ArithmeticDevelopedObservedNode.now p n v b)):bounds G p n v b.
Proof.
 repeat split;eapply(ArithmeticDevelopedObservedNode.open_node G p n v b _ pt);intros J z d g h more row;cbn[rename_formula];rewrite ArithmeticUniformStampObservers.rank_ren.
 all:pose(field:=ArithmeticRankedCompactRows.field J(ArithmeticUniformRankedNodes.pars(rr z p))d(rn z n)(rn z v)(rn z b)g h);
 first[exact(field 1 row)|exact(field 2 row)|exact(field 3 row)].
Qed.

Theorem after_first G p q D n t l v b m u a y c
 (r:derives G(ready p q))(wide:derives G(Le(size p)D))(dst:bounds G p m u a)(suffix:tail0 G p n t l v b m u a y c)
 (last:derives G(edge p m u a y c))(lam:derives G(shape true y)):derives G(Not(inert D v)).
Proof.
 destruct suffix as [[_ same]|[pt route]].
 - apply imp_intro;pose(eq0:=ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ same)).
   eapply imp_elim;[eapply(ArithmeticFusedOccurrenceCopySpineClosed.no_lambda _ D y);eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;
     [apply under;exact eq0|apply here]|apply under;exact lam].
 - exact(ArithmeticDevelopedInertPath.excludes G p q D n v b m u a y c r wide(observed_bounds G p n v b pt)dst route last lam).
Qed.

Theorem variable_spine G p q D n t l v b m u a y c f x
 (r:derives G(ready p q))(wide:derives G(Le(size p)D))(dst:bounds G p m u a)(suffix:tail0 G p n t l v b m u a y c)
 (last:derives G(edge p m u a y c))(lam:derives G(shape true y))(kept:derives G(Eq(app f x)v))(head:derives G(inert D f)):derives G Bot.
Proof.
 destruct suffix as [[_ same]|[pt route]];[exact(direct G n v b m y c f x kept same lam)|].
 eapply(ArithmeticDevelopedObservedNode.open_node G p n v b Bot pt);intros J z d g h more row.
 pose(P:=rr z p). pose(field:=ArithmeticRankedCompactRows.field J(ArithmeticUniformRankedNodes.pars P)d(rn z n)(rn z v)(rn z b)g h).
 assert(src:bounds J P(rn z n)(rn z v)(rn z b))by(repeat split;first[exact(field 1 row)|exact(field 2 row)|exact(field 3 row)]).
 pose proof(more _ wide)as space;cbn[rename_formula]in space;unfold size in space;rewrite ArithmeticLiftedPassStorage.size_ren in space.
 pose proof(more _ kept)as kv;cbn[rename_formula]in kv;rewrite ArithmeticBinaryConstructors.binary_rename in kv.
 assert(vd:derives J(Le(rn z v)(rn z D)))by(eapply transitive;[exact(field 2 row)|eapply transitive;[apply ArithmeticLiftedPassRows.rank_room|exact space]]).
 pose proof(more _ route)as path;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in path.
 eapply imp_elim;[eapply(ArithmeticDevelopedInertPath.excludes J P(rr z q)(rn z D)(rn z n)(rn z v)(rn z b)(rn z m)(rn z u)(rn z a)(rn z y)(rn z c));
 [lift more r ArithmeticLiftedPassStorage.ready_ren|exact space|exact src|exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more dst)|exact path|
 lift more last ArithmeticLiftedPassInvariant.graph_ren|lift more lam ArithmeticFusedOccurrenceCopyHead.shape_ren]|].
 eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[exact kv|apply ArithmeticFusedOccurrenceCopySpineClosed.application;[eapply left_equality;[apply symmetry;exact kv|exact vd]|lift more head ArithmeticFusedOccurrenceCopySpineClosed.inert_ren]].
Qed.

Lemma normal_kept G P Q n k a b x Z (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (fn:derives G(nf P n(rigid k a b)))(arg:derives G(nf Q n x))
 (go:forall J z M,mv G J z->derives J(conditions M)->derives J(nf M(rn z n)(rn z(app(rigid k a b)x)))->derives J(rename_formula z Z)):derives G Z.
Proof.
 pose(t:=app(rigid k a b)x). pose(w:=sum[n;t;syntax_bound P;normal_bound P;syntax_bound Q;normal_bound Q]).
 eapply(ArithmeticSourceModelWitnesses.with_model G w);intros J z R N T A more _ _ _ _ cfg.
 pose(M:=ArithmeticTypedModelSyntax.instance(rn z w)R N T A).
 assert(ip:derives J(ArithmeticTypedSourceTransfer.includes(rename_parameters z P)M)).
 { apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;lift more mp conditions_rename|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact cfg|apply and_intro]].
   all:eapply transitive;[apply(more(Le _ w));unfold w;ArithmeticFusedZeroSelection.pick|first[apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]]. }
 assert(iq:derives J(ArithmeticTypedSourceTransfer.includes(rename_parameters z Q)M)).
 { apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;lift more mq conditions_rename|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact cfg|apply and_intro]].
   all:eapply transitive;[apply(more(Le _ w));unfold w;ArithmeticFusedZeroSelection.pick|first[apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]]. }
 pose proof(more _ fn)as f0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in f0.
 pose(f1:=ArithmeticTypedSourceTransfer.auxiliary J _ _ ArithmeticNormalizedProgram.Normal _ ip f0).
 pose proof(more _ arg)as a0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in a0.
 pose(x1:=ArithmeticTypedSourceTransfer.auxiliary J _ _ ArithmeticNormalizedProgram.Normal _ iq a0).
 assert(bn:derives J(Le(rn z n)(rn z w)))by(apply(more(Le n w));unfold w;ArithmeticFusedZeroSelection.pick).
 assert(bt:derives J(Le(rn z t)(rn z w)))by(apply(more(Le t w));unfold w;ArithmeticFusedZeroSelection.pick).
 eapply(go J z M more cfg);unfold t in bt;rewrite ArithmeticBinaryConstructors.binary_rename in bt|-*.
 destruct k;cbn[rigid]in f1,bt|-*;repeat first[rewrite ArithmeticArgumentPruning.unary_rename in f1,bt|-*|rewrite ArithmeticBinaryConstructors.binary_rename in f1,bt|-*].
 all:eapply ArithmeticHereditaryNormalOperations.neutral_apply;[discriminate|exact cfg|exact bn|exact bt|exact f1|exact x1].
Qed.

Theorem normals G P Q p q n t l v b m u a y c k i j x
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(fn:derives G(nf P n(rigid k i j)))(arg:derives G(nf Q n x))
 (bank0:derives G(bank p))(r:derives G(ready p q))(dst:bounds G p m u a)(suffix:tail0 G p n t l v b m u a y c)
 (last:derives G(edge p m u a y c))(non:derives G(Not(shape true u)))(lam:derives G(shape true y))(kept:derives G(Eq(app(rigid k i j)x)v)):derives G Bot.
Proof.
 destruct suffix as [[_ same]|[pt route]];[exact(direct G n v b m y c _ x kept same lam)|].
 eapply(normal_kept G P Q n k i j x Bot mp mq fn arg);intros J z M more cfg term0.
 assert(actual:derives J(nf M(rn z n)(rn z v))).
 { eapply ArithmeticFactTransport.transport;[|exact term0];repeat first[split|exact tt|apply eq_reflexivity|exact(more _ kept)]. }
 eapply(ArithmeticDevelopedNormalFiring.excludes J M(rr z p)(rr z q)(rn z n)(rn z v)(rn z b)(rn z m)(rn z u)(rn z a)(rn z y)(rn z c)cfg actual).
 - lift more pt ArithmeticDevelopedObservedNode.now_ren.
 - lift more bank0 ArithmeticUniformStampObservers.models_ren.
 - lift more r ArithmeticLiftedPassStorage.ready_ren.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more dst).
 - pose proof(more _ route)as path;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in path;exact path.
 - lift more last ArithmeticLiftedPassInvariant.graph_ren.
 - pose proof(more _ non)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no;exact no.
 - lift more lam ArithmeticFusedOccurrenceCopyHead.shape_ren.
Qed.
End ArithmeticDevelopedKeptFiring.
Print Assumptions ArithmeticDevelopedKeptFiring.after_first.
Print Assumptions ArithmeticDevelopedKeptFiring.variable_spine.
Print Assumptions ArithmeticDevelopedKeptFiring.normals.
