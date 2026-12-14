(** At the retained neutral read, the earlier typing stamp supplies the five premises of the actual funded application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandQuery ArithmeticFusedOperandStamp ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedSymbolicOffsetRoot
 ArithmeticDevelopedClassifierNormal ArithmeticTypedSourceProductTyping ArithmeticCapturedPairedBinders ArithmeticCapturedBinderRows ArithmeticHereditaryNormalSyntax
 ArithmeticNormalizedProgram ArithmeticFusedOperandApplicationFormation ArithmeticFusedOperandApplicationGrade ArithmeticFusedPathDeclarationNeutralEndpoint ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceModelWitnesses ArithmeticTypedSourceTransfer ArithmeticFusedOperandNeutralChildren ArithmeticFusedOperandDeclarationMaps ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationFunded
 ArithmeticFusedPathDeclarationNeutralVariables ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicFreshLookup
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedPathDeclarationProductFormation ArithmeticFusedPathDeclarationAllocation ArithmeticOffsetOutputObserver
 ArithmeticCapturedInnerReadCases ArithmeticNeutralTraceReadback ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicCapturedFrontier ArithmeticProjectedRawInput ArithmeticFusedPathDeclarationCompact
 ArithmeticDevelopedVariableProduct ArithmeticFusedPathDeclarationNeutral ArithmeticRankStampNodes ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning.
Module ArithmeticFusedOperandFundedNeutral.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation readrow:=ArithmeticCapturedBinderRows.row. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation target:=ArithmeticFusedPathDeclarationNeutralEndpoint.children. Local Abbreviation formed:=ArithmeticFusedOperandApplicationFormation.formed.
Local Abbreviation slots:=ArithmeticFusedOperandQuery.slots. Local Abbreviation state:=ArithmeticFusedOperandQuery.state.

Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation parts:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation pay:=ArithmeticFusedSymbolicLambdaReturn.price.
Local Abbreviation seen0:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Neutral).
Local Abbreviation raw Q k u t x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;t;x]).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation observer:=ArithmeticFusedPathDeclarationNeutralVariables.observer.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation var:=(unary TVar).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.

Lemma in_scene G Q F T R budget v r p q root s D C (base:basis G Q F T R budget v r p q root s D C):
 derives G(scene Q F v r(s 0)(s 2)(s 1)D(s 3)).
Proof.
 pose(path:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.physical base))).
 pose(site:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticFusedPathDeclarationHead.ready base)(ArithmeticFusedPathDeclarationHead.frame base)(ArithmeticFusedPathDeclarationHead.start base)path).
 pose(bounds:=ArithmeticFusedPathDeclarationSortRanks.dimensions _ _ _ _ _ _ _ _ _ _ _ _ _ _ base).
 pose(wf:=ArithmeticFusedPathDeclarationSortRanks.wf_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ base).
 apply and_intro;[exact(ArithmeticFusedSymbolicTargetWindow.initial G(ceil v)(s 1)D(and_right _ _ _ bounds))|apply and_intro;[field site|apply and_intro]].
 - exact(imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ site))wf).
 - exact(ArithmeticFusedOperandDeclarationMaps.initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ base).
Qed.

Lemma observe_source G Q M j n C f a X U V ca av cb bv tr hc ha (inc0:derives G(inc Q M))(source:derives G(parts Q j n C f a X U V ca av cb bv tr hc ha)):
 derives G(mix Q M j n C f a X U V ca av cb bv tr hc ha).
Proof.
 pose(os:=and_left _ _ _ source). pose(oa:=and_left _ _ _ (and_right _ _ _ source)).
 apply and_intro;[|apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ source))]].
 all:apply and_intro;[apply and_intro|];first[exact(and_left _ _ _ (and_left _ _ _ os))|exact(and_left _ _ _ (and_left _ _ _ oa))|
 exact(and_right _ _ _ os)|exact(and_right _ _ _ oa)|eapply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ inc0);first[exact(and_right _ _ _ (and_left _ _ _ os))|exact(and_right _ _ _ (and_left _ _ _ oa))]].
Qed.

Theorem at_components G Q K F T R budget v r p q root s D C j f a U V ca av cb bv tr hc ha fr ar w xp dp P l
 (M:=dst F T R)(base:basis G Q F T R budget v r p q root s D C)(res:sup G Q K M F T R budget v r)
 (prev:derives G(stamp Q K M F v r j))(transfer:derives G(inc Q K))(fit:derives G(Le j(low Q)))
 (root_n:derives G(Eq(r 0)(root 0)))(root_u:derives G(Eq(r 2)(root 3)))
 (fund:derives G(pay Q M))(fq:derives G(frame q))(cap:derives G(observer q v))
 (src:derives G(parts Q j(Succ(s 0))(s 1)f a(s 5)U V ca av cb bv tr hc ha))
 (rawf:derives G(raw Q(s 2)(s 3)f fr))(rawa:derives G(raw Q(s 2)(s 3)a ar))(seen:derives G(seen0 Q(s 0)fr ar(s 7)(s 8)w))
 (product:derives G(readrow K(s 0)(s 2)(s 3)(pi U V)xp dp P))(kids:derives G(fields K false(s 0)(s 2)(s 3)U V xp dp P l)):
 derives G(ty M(s 0)D(s 8)(s 11)).
Proof.
 pose(original:=observe_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticFusedPathDeclarationHead.inside base)src).
 pose(geo:=in_scene _ _ _ _ _ _ _ _ _ _ _ _ _ _ base).
 pose(scoped:=ArithmeticFusedPathDeclarationNeutralVariables.origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ base root_n root_u).
 pose(st:=and_left _ _ _ (ArithmeticFusedPathDeclarationHead.physical base)).
 pose(window:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.physical base)))).
 pose(obs0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))).
 pose(rf:=and_intro _ _ _ rawf(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ seen)))).
 pose(ra:=and_intro _ _ _ rawa(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ seen)))).
 pose(promote:=ArithmeticFusedSymbolicFreshLookup.row_up G Q K(s 0)(s 2)(s 3)).
 pose(children:=ArithmeticFusedOperandNeutralChildren.at_product G Q K F T R budget v r j(s 0)(s 2)(s 1)D(s 3)f a(s 5)U V ca av cb bv tr hc ha
 fr(unary CVar(w 0))(w 3)ar(w 1)(w 4)xp dp P l(s 9)(s 10)(s 11)res prev geo fit original(promote _ _ _ _ transfer rf)(promote _ _ _ _ transfer ra)
 product kids(promote _ _ _ _ transfer(and_left _ _ _ obs0))).
 assert(fees:derives G(ArithmeticNeutralTraceReadback.fields q(s 12)v))by(apply and_intro;[field cap|apply and_intro;[field cap|apply and_intro;[field cap|eapply transitive;[exact(and_left _ _ _ (and_right _ _ _ obs0))|field cap]]]]).
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationHead.ready base)). pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res). pose(mr:=original_model _ _ mk).
 assert(cod:derives G(readrow K(Succ(s 0))(Succ(s 2))(l 0)V(l 2)(l 4)(l 6)))by field kids.
 eapply(ArithmeticFusedPathDeclarationFunded.application G Q M K p q s v D j f a U V ca av cb bv tr hc ha fr ar w(l 2)(l 6)(l 4)(l 0)(l 5)
 mq mm mk(ArithmeticFusedPathDeclarationHead.inside base)fund fq(ArithmeticFusedPathDeclarationHead.funds base)(ArithmeticFusedPathDeclarationHead.small base)(ArithmeticFusedPathDeclarationProductRanks.ksize res)
 fees st window(fst scoped)(snd scoped)src rawa seen).
 - exists(syntax_bound K),(syntax_table K);split;[exact mr|field kids].
 - exists(syntax_bound K),(syntax_table K);split;[exact mr|exact(and_left _ _ _ cod)].
 - exact(and_right _ _ _ cod).
 - exact children.
Qed.

Theorem at_read G Q K F T R budget v r p q root s D C j f a U V ca av cb bv tr hc ha fr ar w xp dp P
 (M:=dst F T R)(base:basis G Q F T R budget v r p q root s D C)(res:sup G Q K M F T R budget v r)
 (prev:derives G(stamp Q K M F v r j))(transfer:derives G(inc Q K))(fit:derives G(Le j(low Q)))
 (root_n:derives G(Eq(r 0)(root 0)))(root_u:derives G(Eq(r 2)(root 3)))(fund:derives G(pay Q M))(fq:derives G(frame q))(cap:derives G(observer q v))
 (src:derives G(parts Q j(Succ(s 0))(s 1)f a(s 5)U V ca av cb bv tr hc ha))
 (rawf:derives G(raw Q(s 2)(s 3)f fr))(rawa:derives G(raw Q(s 2)(s 3)a ar))(seen:derives G(seen0 Q(s 0)fr ar(s 7)(s 8)w))
 (product:derives G(readrow K(s 0)(s 2)(s 3)(pi U V)xp dp P)):
 derives G(ty M(s 0)D(s 8)(s 11)).
Proof.
 eapply(ArithmeticCapturedPairedBinders.one G K false(s 0)(s 2)(s 3)(pi U V)U V xp dp P _ (ArithmeticFusedPathDeclarationProductRanks.compact res)(eq_reflexivity G _)product).
 intros J e l m kids;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof(m _ product)as pr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in pr.
 exact(at_components J(rename_parameters e Q)(rename_parameters e K)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)(rr e p)(rr e q)(rr e root)(rr e s)(rn e D)(rn e C)
 (rn e j)(rn e f)(rn e a)(rn e U)(rn e V)(rn e ca)(rn e av)(rn e cb)(rn e bv)(rn e tr)(rn e hc)(rn e ha)(rn e fr)(rn e ar)(rr e w)(rn e xp)(rn e dp)(rn e P)l
 (ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base)(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)
 ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)ltac:(lift m transfer ArithmeticTypedSourceTransfer.includes_rename)(m _ fit)(m _ root_n)(m _ root_u)
 ltac:(lift m fund ArithmeticFusedSymbolicLambdaReturn.price_ren)ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename)
 ltac:(lift m cap ArithmeticFusedPathDeclarationNeutralVariables.observer_ren)ltac:(lift m src ArithmeticFusedPathDeclarationApplicationSource.fields_ren)
 ltac:(lift m rawf fact_rename)ltac:(lift m rawa fact_rename)ltac:(lift m seen ArithmeticFusedPathDeclarationNeutral.obs_ren)pr kids).
Qed.

Theorem variable G Q F T R H T1 R1 budget v r p q root s D C j f name a U V ca av cb bv tr hc ha fr ar w
 (M:=dst F T R)(K:=dst H T1 R1)(base:basis G Q F T R budget v r p q root s D C)(sm:derives G(cfg Q H T1 R1 v r))
 (credit:derives G(Le(iterate 1200 v)budget))(prev:derives G(stamp Q K M F v r j))(fit:derives G(Le j(low Q)))
 (root_n:derives G(Eq(r 0)(root 0)))(root_u:derives G(Eq(r 2)(root 3)))(fund:derives G(pay Q M))(fq:derives G(frame q))(cap:derives G(observer q v))
 (src:derives G(parts Q j(Succ(s 0))(s 1)f a(s 5)U V ca av cb bv tr hc ha))
 (rawf:derives G(raw Q(s 2)(s 3)f fr))(rawa:derives G(raw Q(s 2)(s 3)a ar))(seen:derives G(seen0 Q(s 0)fr ar(s 7)(s 8)w))
 (shape:derives G(Eq f(var name))):derives G(ty M(s 0)D(s 8)(s 11)).
Proof.
 pose(state:=and_left _ _ _ (ArithmeticFusedPathDeclarationHead.physical base)).
 pose(path:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.physical base))).
 pose(map0:=ArithmeticFusedPathDeclarationCompact.root _ _ _ _ _ _ _ _ _ _ _ _ sm(ArithmeticFusedPathDeclarationHead.frame base)
  (and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.start base)))root_n(symmetry _ _ _ (ArithmeticFusedPathDeclarationHead.cut0 base))root_u path).
 pose(wf:=ArithmeticFusedPathDeclarationSortRanks.wf_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ base).
 pose(mq:=and_left _ _ _ sm). pose(mk:=and_left _ _ _ (and_right _ _ _ sm)).
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.ready base))).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ sm))).
 pose(sz:=ArithmeticFusedPathDeclarationHead.price _ _ _ (ArithmeticFusedPathDeclarationAllocation.compact G H T1 R1 v alloc)).
 pose(res:=ArithmeticFusedPathDeclarationProductFormation.resources _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base credit mk sz mm).
 pose(space:=ArithmeticOffsetOutputObserver.space _ _ _ alloc). pose(qsize:=ArithmeticFusedPathDeclarationHead.small base).
 assert(transfer:derives G(inc Q K)).
 {apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mq)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mk)|apply and_intro]].
  - eapply transitive;[exact(and_left _ _ _ qsize)|eapply transitive;[apply increasing|exact(and_left _ _ _ space)]].
  - eapply transitive;[exact(and_right _ _ _ qsize)|eapply transitive;[apply increasing|exact(and_right _ _ _ space)]]. }
 assert(fn:derives G(ty Q(Succ(s 0))(s 1)(var name)(pi U V)))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src)))];eqs).
 eapply(ArithmeticDevelopedVariableProduct.fixed_variable_in G Q F T R H T1 R1 budget v r p q root s D name(pi U V)_ (ArithmeticFusedPathDeclarationHead.ready base)
  (ArithmeticFusedPathDeclarationHead.frame base)(ArithmeticFusedPathDeclarationHead.start base)(ArithmeticFusedPathDeclarationHead.cut0 base)(ArithmeticFusedPathDeclarationHead.ctx base)path wf sm map0 state fn).
 intros J e xp dp P m row0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename;rewrite ArithmeticBinaryConstructors.binary_rename in row0.
 exact(at_read J(rename_parameters e Q)(rename_parameters e K)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)(rr e p)(rr e q)(rr e root)(rr e s)(rn e D)(rn e C)
 (rn e j)(rn e f)(rn e a)(rn e U)(rn e V)(rn e ca)(rn e av)(rn e cb)(rn e bv)(rn e tr)(rn e hc)(rn e ha)(rn e fr)(rn e ar)(rr e w)xp dp P
 (ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base)(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)
 ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)ltac:(lift m transfer ArithmeticTypedSourceTransfer.includes_rename)(m _ fit)(m _ root_n)(m _ root_u)
 ltac:(lift m fund ArithmeticFusedSymbolicLambdaReturn.price_ren)ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename)ltac:(lift m cap ArithmeticFusedPathDeclarationNeutralVariables.observer_ren)
 ltac:(lift m src ArithmeticFusedPathDeclarationApplicationSource.fields_ren)ltac:(lift m rawf fact_rename)ltac:(lift m rawa fact_rename)ltac:(lift m seen ArithmeticFusedPathDeclarationNeutral.obs_ren)row0).
Qed.
End ArithmeticFusedOperandFundedNeutral.
Print Assumptions ArithmeticFusedOperandFundedNeutral.at_read.
Print Assumptions ArithmeticFusedOperandFundedNeutral.variable.
