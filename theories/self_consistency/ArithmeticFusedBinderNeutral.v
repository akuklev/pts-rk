(** A retained neutral application whose hidden function classifier has an application-free syntax certificate. *)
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
 ArithmeticFusedOperandFundedNeutral ArithmeticFusedBinderClassifier ArithmeticBinderSkeletonCertified ArithmeticFusedPathDeclarationNeutral ArithmeticRankStampNodes ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning.
Module ArithmeticFusedBinderNeutral.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. 
 Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
 Local Abbreviation pi:=(binary TPi). 
 
 Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
 
 Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
 
Local Opaque iterate.

Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
 
 

Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation parts:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation pay:=ArithmeticFusedSymbolicLambdaReturn.price.
Local Abbreviation seen0:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Neutral).
Local Abbreviation raw Q k u t x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;t;x]).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation observer:=ArithmeticFusedPathDeclarationNeutralVariables.observer.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. 


Theorem application G Q F T R H T1 R1 budget v r p q root s D C j f a U V ca av cb bv tr hc ha fr ar w
 (M:=dst F T R)(K:=dst H T1 R1)(base:basis G Q F T R budget v r p q root s D C)(sm:derives G(cfg Q H T1 R1 v r))
 (credit:derives G(Le(iterate 1200 v)budget))(prev:derives G(stamp Q K M F v r j))(fit:derives G(Le j(low Q)))
 (root_n:derives G(Eq(r 0)(root 0)))(root_u:derives G(Eq(r 2)(root 3)))(fund:derives G(pay Q M))(fq:derives G(frame q))(cap:derives G(observer q v))
 (src:derives G(parts Q j(Succ(s 0))(s 1)f a(s 5)U V ca av cb bv tr hc ha))
 (rawf:derives G(raw Q(s 2)(s 3)f fr))(rawa:derives G(raw Q(s 2)(s 3)a ar))(seen:derives G(seen0 Q(s 0)fr ar(s 7)(s 8)w))
 (grammar:derives G(ArithmeticBinderSkeletonCertified.pure(normal_bound Q)(pi U V))):derives G(ty M(s 0)D(s 8)(s 11)).
Proof.
 pose(path:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.physical base))).
 pose(site:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticFusedPathDeclarationHead.ready base)(ArithmeticFusedPathDeclarationHead.frame base)(ArithmeticFusedPathDeclarationHead.start base)path).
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
 pose(fn:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src))).
 pose(height:=height_monotone 306 942 ltac:(lia) G v).
 eapply(ArithmeticFusedBinderClassifier.on_path G K Q F T R v r(s 0)(s 2)(s 1)D(s 3)f(pi U V)f fr _ mk mq mm(and_left _ _ _ qsize)(and_right _ _ _ qsize)site wf grammar fn rawf
 (transitive _ _ _ _ height(and_left _ _ _ space))(transitive _ _ _ _ height(and_right _ _ _ space))).
 intros J e xp dp m row0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename;rewrite ArithmeticBinaryConstructors.binary_rename in row0.
 exact(ArithmeticFusedOperandFundedNeutral.at_read J(rename_parameters e Q)(rename_parameters e K)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)(rr e p)(rr e q)(rr e root)(rr e s)(rn e D)(rn e C)
 (rn e j)(rn e f)(rn e a)(rn e U)(rn e V)(rn e ca)(rn e av)(rn e cb)(rn e bv)(rn e tr)(rn e hc)(rn e ha)(rn e fr)(rn e ar)(rr e w)xp dp xp
 (ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base)(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)
 ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)ltac:(lift m transfer ArithmeticTypedSourceTransfer.includes_rename)(m _ fit)(m _ root_n)(m _ root_u)
 ltac:(lift m fund ArithmeticFusedSymbolicLambdaReturn.price_ren)ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename)ltac:(lift m cap ArithmeticFusedPathDeclarationNeutralVariables.observer_ren)
 ltac:(lift m src ArithmeticFusedPathDeclarationApplicationSource.fields_ren)ltac:(lift m rawf fact_rename)ltac:(lift m rawa fact_rename)ltac:(lift m seen ArithmeticFusedPathDeclarationNeutral.obs_ren)row0).
Qed.
End ArithmeticFusedBinderNeutral.
Print Assumptions ArithmeticFusedBinderNeutral.application.
