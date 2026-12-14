(** Trace the actual argument substitution and stamp copy back to the
    source lambda's two subterms, including its initial binder offset. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticRankedRedexProgram
 ArithmeticOffsetShiftProgram ArithmeticOffsetShiftNodeView ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticFusedOccurrenceCopyTree ArithmeticUniformStampObservers ArithmeticOccurrenceRouteAlternatives ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix
 ArithmeticDevelopedBinderPrefix ArithmeticDevelopedBinderAlignment ArithmeticDevelopedSelectedContractum ArithmeticDevelopedOffsetContractum
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedContractumBody.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation fs:=(nat->term).
Local Abbreviation lam:=(binary TLam). Local Abbreviation tag:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation align:=ArithmeticDevelopedBinderAlignment.alignment. Local Abbreviation pre:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.contractum. Local Abbreviation concrete:=ArithmeticDevelopedSelectedContractum.run.
Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields. Local Abbreviation om:=ArithmeticOffsetShiftProgram.model. Local Abbreviation off:=ArithmeticOffsetShiftProgram.fact.
Lemma tag_ren g i al bl f:rn f(tag g i al bl)=tag(rn f g)(rn f i)(rn f al)(rn f bl).
Proof. unfold tag;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Definition observation G p q n A t al bl m F L x b y a i X:=forall K f s,mv G K f->
 (forall k,k<7->derives K(Le(s k)(rn f(q 0))))->
 derives K(align(ren f p)(rn f n)(rn f A)(rn f t)(rn f al)(rn f bl)(rn f m)(s 2)(s 3)(s 5)(s 6))->
 derives K(concrete(fields(ren f q)(rn f x)(rn f b)(rn f i))(rn f F)(rn f L)(rn f m)(rn f y)(rn f a)s)->
 derives K(rename_formula f X).
Theorem named G p q n A t g j al bl m F L x b y a i X (mp:derives G(models p))(src:bounds G p n(lam A t)(tag g j al bl))(dst:bounds G p m F L)
 (path:derives G(pre p(key n(lam A t)(tag g j al bl))(key m F L)))(actual:derives G(run q m F x L b y a i))
 (go:observation G p q n A t al bl m F L x b y a i X):derives G X.
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticDevelopedSelectedContractum.language G true(fields q x b i)F L m y a);[exact actual|].
 intros K f s ext fit row.
 pose proof(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext src)as sc;rewrite ArithmeticBinaryConstructors.binary_rename,tag_ren in sc.
 pose proof(ext _ path)as route;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticBinaryConstructors.binary_rename,tag_ren in route.
 pose proof(ext _ mp)as md;rewrite ArithmeticUniformStampObservers.models_ren in md.
 eapply(go K f s ext fit);[|exact row].
 eapply(ArithmeticDevelopedBinderAlignment.at_lambda K(ren f p)(rn f n)(rn f A)(rn f t)(rn f g)(rn f j)(rn f al)(rn f bl)(rn f m)(rn f F)(rn f L)(s 2)(s 3)(s 4)(rn f i)(s 5)(s 6)md sc
 (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext dst)route);[exact(and_left _ _ _ row)|exact(and_left _ _ _ (and_right _ _ _ row))].
Qed.
Theorem at_offset G W R z O p q n A t g j al bl k uf l m F L x b y a i X (raw:derives G(om W R z O(Succ W)))
 (shift:derives G(off O(Succ W)Zero k(lam A t)uf))(mark:derives G(Eq l(tag g j al bl)))
 (model:derives G(models p))(src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(pre p(key n uf l)(key m F L)))(sweep:derives G(run q m F x L b y a i))
 (go:forall K f A0 t0,mv G K f->derives K(Eq(rn f uf)(lam A0 t0))->
 derives K(off(rn f O)(Succ(rn f W))Zero(rn f k)(rn f A)A0)->derives K(off(rn f O)(Succ(rn f W))(Succ Zero)(rn f k)(rn f t)t0)->
 observation K(ren f p)(ren f q)(rn f n)A0 t0(rn f al)(rn f bl)(rn f m)(rn f F)(rn f L)(rn f x)(rn f b)(rn f y)(rn f a)(rn f i)(rename_formula f X)):derives G X.
Proof.
 pose(nodes:=ArithmeticOffsetShiftNodeView.node_view G ArithmeticBinaryConstructors.LamNode W R z O Zero k A t uf raw shift).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact nodes];unfold ArithmeticQuantifierBlocks.raise.
 pose(f:=fun k=>2+k).
 match goal with |-derives (?H::?J) _=>pose(K:=H::J);pose(ext:=ArithmeticSourceModelWitnesses.under_block 2 G W H);pose(parts:=here J H)end.
 pose(et:=and_left _ _ _ parts). pose proof(ext _ mark)as el;cbn[rename_formula]in el;rewrite tag_ren in el.
 pose proof(ext _ route)as old;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in old.
 pose(ch:=ArithmeticCallCongruence.pair_equal K _ _ _ _ (eq_reflexivity K(rn f n))(ArithmeticCallCongruence.pair_equal K _ _ _ _ et el)).
 pose(new:=ArithmeticDevelopedBinderPrefix.change_source K(ren f p)_ _ _(symmetry _ _ _ ch)old).
 pose proof(ext _ model)as md;rewrite ArithmeticUniformStampObservers.models_ren in md.
 pose proof(ext _ sweep)as paid;rewrite ArithmeticDevelopedSelectedContractum.ren in paid.
 destruct(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext src)as [[bn bu] bm].
 eapply(named K(ren f p)(ren f q)(rn f n)(Var 1)(Var 0)(rn f g)(rn f j)(rn f al)(rn f bl)(rn f m)(rn f F)(rn f L)(rn f x)(rn f b)(rn f y)(rn f a)(rn f i)(rename_formula f X)md);
 [repeat split;[exact bn|exact(left_equality _ _ _ _ et bu)|exact(left_equality _ _ _ _ el bm)]|exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext dst)|exact new|exact paid|].
 exact(go K f(Var 1)(Var 0)ext et(and_left _ _ _ (and_right _ _ _ parts))(and_right _ _ _ (and_right _ _ _ parts))).
Qed.
End ArithmeticDevelopedContractumBody.
Print Assumptions ArithmeticDevelopedContractumBody.at_offset.
