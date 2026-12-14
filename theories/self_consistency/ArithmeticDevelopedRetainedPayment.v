(** At a retained application, pay the physical operator from earlier
    cutoff launches of its own original operator. Each launch supplies
    its own formation and measure. The location test only identifies the
    source judgment and the marked lambda returned by that launch. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticCheckerProgram ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticFusedPathDeclarationNestedReturn ArithmeticDevelopedRegionalOperatorReturn ArithmeticDevelopedClassifierSelectedReturn ArithmeticDevelopedRegionalReturns
 ArithmeticDevelopedRegionalFiring ArithmeticDevelopedQueryPath ArithmeticDevelopedPathInvariant ArithmeticDevelopedObservedNode
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyTree
 ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticLiftedPassCases ArithmeticLiftedPassProgram ArithmeticLiftedPassStorage ArithmeticDevelopedOffsetInduction
 ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticRankedRedexProgram ArithmeticFusedOccurrenceCopyOperatorCases
 ArithmeticDevelopedClassifierOperators ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedRigidReturn ArithmeticTreeCodes
 ArithmeticRankedCompactRows ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData EAProofTactics.
Module ArithmeticDevelopedRetainedPayment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation path:=ArithmeticDevelopedQueryPath.path. Local Abbreviation room:=ArithmeticDevelopedQueryPath.room.
Local Abbreviation edge:=ArithmeticDevelopedQueryPath.pass. Local Abbreviation head:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation fits:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation bank:=ArithmeticUniformStampObservers.models.
Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation loc:=ArithmeticFusedOccurrenceCopyActiveLayer.location. Local Abbreviation pay:=ArithmeticDevelopedRegionalFiring.payment.
Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation cutoff:=ArithmeticDevelopedClassifierSelectedReturn.cutoff_run.

Inductive placement G X n E fn u l : Type :=
| from_cutoff N D t W m v b :
    cutoff G X N D t W m v b ->
    derives G(Eq N n) -> derives G(Eq D E) -> derives G(Eq t fn) ->
    derives G(Eq u v) -> derives G(Eq l b) -> placement G X n E fn u l.

Definition launches G X n E fn p start := forall J f s, mv G J f ->
 room J(ren f p)s -> derives J(path(ren f p)(rn f start)(key(s 0)(s 1)(s 2))) ->
 derives J(edge(ren f p)s) -> derives J(Not(head(s 1))) -> derives J(head(s 4)) ->
 forall K h v,mv J K h->
 (forall i,i<ArithmeticLiftedPassProgram.arity ArithmeticLiftedPassProgram.Beta->
   derives K(Le(v i)(rn h(ArithmeticLiftedPassStorage.fields(ren f p)0))))->
 derives K(Eq(v 0)(rn h(s 0)))-> derives K(Eq(app(v 1)(v 2))(rn h(s 1)))->
 derives K(Eq(tag(v 5)(v 3)(v 4))(rn h(s 2)))->
 derives K(Eq(v 12)(rn h(s 4)))->derives K(Eq(v 13)(rn h(s 5)))->
 derives K(ArithmeticLiftedPassCases.observations(ren h(ArithmeticLiftedPassStorage.fields(ren f p)))ArithmeticLiftedPassProgram.Beta v)->
 placement K(rx h(rx f X))(rn h(rn f n))(rn h(rn f E))(rn h(rn f fn))(rn h(s 4))(rn h(s 5)).

Theorem comparisons G X n E fn x T o p q start xg j
 (ok:derives G(ready X))(signed:derives G(origin X n E fn x T o))(md:derives G(bank p))
 (passes:derives G(ArithmeticLiftedPassStorage.ready p q))
 (prices:derives G(And(Eq xg(o 3))(Eq j(o 5))))(earlier:launches G X n E fn p start):
 ArithmeticDevelopedRegionalReturns.first_returns G p start xg j.
Proof.
 intros J f s more limits trace step flat;apply imp_intro.
 pose(H:=head(s 4));pose(K:=H::J).
 assert(m:mv G K f)by(intros Z z;apply under;exact(more _ z)).
 assert(stored:derives K(ready(rx f X)))by(lift m ok ArithmeticSelectedStampLeaves.ready_ren).
 assert(signed0:derives K(origin(rx f X)(rn f n)(rn f E)(rn f fn)(rn f x)(rn f T)(ren f o)))
   by(lift m signed ArithmeticOriginalApplicationOccurrences.origin_ren).
 assert(model0:derives K(bank(ren f p)))by(lift m md ArithmeticUniformStampObservers.models_ren).
 pose(ag0:=m _ (and_left _ _ _ prices));pose(fee0:=m _ (and_right _ _ _ prices)).
 pose(seen:=under J H _ (and_right _ _ _ step));pose(lambda:=here J H).
 eapply(ArithmeticDevelopedRegionalReturns.first_beta K(ren f p)(ren f q)s);
 [lift m passes ArithmeticLiftedPassStorage.ready_ren|apply under;exact step|apply under;exact flat|exact lambda|].
 intros L h vv extend bounds level input label output mark data.
 destruct(earlier K f s m ltac:(intros k b;apply under;exact(limits k b))
    (under J H _ trace)(under J H _ step)(under J H _ flat)lambda L h vv extend bounds level input label output mark data)
   as[N D t W m0 v b hist depth ctx name term_at mark_at].
 destruct(ArithmeticDevelopedClassifierSelectedReturn.cutoff_launch _ _ _ _ _ _ _ _ _ hist)
   as[U V ca a cb c typed formed mw check].
 rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 eapply(ArithmeticDevelopedRegionalOperatorReturn.at_observation L(rx h(rx f X))(rn h(rn f n))(rn h(rn f E))(rn h(rn f fn))
   (rn h(rn f x))(rn h(rn f T))(ren h(ren f o))(ren h(ren f p))(rn h(rn f xg))(rn h(rn f j))
    N D t U V ca a cb c W m0 v b(rn h(s 0))(rn h(s 4))(rn h(s 5))).
 - lift extend stored ArithmeticSelectedStampLeaves.ready_ren.
 - lift extend signed0 ArithmeticOriginalApplicationOccurrences.origin_ren.
 - lift extend model0 ArithmeticUniformStampObservers.models_ren.
 - exact(extend _ ag0).
 - exact(extend _ fee0).
 - exact typed.
 - exact formed.
 - exact depth.
 - exact ctx.
 - exact name.
 - exact mw.
 - exact check.
 - exact term_at.
 - exact mark_at.
 - lift extend seen ArithmeticDevelopedObservedNode.now_ren.
 - pose proof (extend _ lambda) as hl. unfold H in hl.
   rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in hl. exact hl.
Qed.

Theorem at_location G X n E fn x T o p q Q cb P s r v z physical arg j i fl xl cap fg fh xg xh k y lab price
 (ok:derives G(ready X))(signed:derives G(origin X n E fn x T o))
 (site:loc G Q p cb P s r false v z physical arg j i fl xl cap fg fh xg xh k y lab price)
 (md:derives G(bank p))(passes:derives G(ArithmeticLiftedPassStorage.ready p q))
 (first:fits G p n(app fn x)(tag(o 5)(o 10)(o 12)))
 (last:fits G p(Succ(z 1))(app physical arg)(tag j fl xl))
 (history:derives G(path p(key n(app fn x)(tag(o 5)(o 10)(o 12)))
                      (key(Succ(z 1))(app physical arg)(tag j fl xl))))
 (kept:derives G(ArithmeticDevelopedClassifierOperators.retained p
   (ArithmeticFusedOccurrenceCopyOperatorCases.fields z k y lab price physical fl cap fg fh v)))
 (earlier:launches G X n E fn p(key(z 1)(z 2)(z 4))):
 derives G(pay p(z 1)(z 2)(z 4)xg j).
Proof.
 pose(prices:=ArithmeticDevelopedRegionalOperatorReturn.history_prices G X n E fn x T o p q Q cb P s r v z physical arg j i fl xl cap fg fh xg xh k y lab price
   ok signed site md passes first last history).
 pose(view:=comparisons G X n E fn x T o p q _ xg j ok signed md passes prices earlier).
 destruct site as [root children prior left right off select copy].
 assert(operator:derives G(ArithmeticRankedRedexCases.entry(pars p)(z 0)(z 1)(z 2)(z 4)(z 6)(ArithmeticRankedRedexCases.first_flag(ArithmeticRankedRedexProgram.Application v)z))).
 { destruct v;exact(fst children). }
 pose(bound:=ArithmeticRankedCompactRows.field G(pars p)(z 0)(z 1)(z 2)(z 4)(z 6)
   (ArithmeticRankedRedexCases.first_flag(ArithmeticRankedRedexProgram.Application v)z)).
 apply ArithmeticDevelopedRegionalReturns.at_first_lambda.
 - exact(pair(pair(bound 1 operator)(bound 2 operator))(bound 3 operator)).
 - eapply(ArithmeticDevelopedRegisteredLeaf.split_head G false(z 2) _ (and_left _ _ _ (and_left _ _ _ kept)));intros J f F A move same.
   unfold Not;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
   exact(ArithmeticDevelopedRigidReturn.not_lambda J TApp(ArithmeticTreeCodes.pair_term F A)(rn f(z 2))ltac:(discriminate)same).
 - exact view.
Qed.
End ArithmeticDevelopedRetainedPayment.
Print Assumptions ArithmeticDevelopedRetainedPayment.comparisons.
Print Assumptions ArithmeticDevelopedRetainedPayment.at_location.
