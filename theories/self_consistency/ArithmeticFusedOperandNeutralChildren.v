(** The real predecessor supplies all five destination judgments for a neutral application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandQuery ArithmeticFusedOperandStamp ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedSymbolicOffsetRoot
 ArithmeticDevelopedClassifierNormal ArithmeticTypedSourceProductTyping ArithmeticCapturedPairedBinders ArithmeticCapturedBinderRows ArithmeticHereditaryNormalSyntax
 ArithmeticNormalizedProgram ArithmeticFusedOperandApplicationFormation ArithmeticFusedOperandApplicationGrade ArithmeticFusedPathDeclarationNeutralEndpoint ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceModelWitnesses ArithmeticTypedSourceTransfer ArithmeticRankStampNodes ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning.
Module ArithmeticFusedOperandNeutralChildren.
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

Lemma operand G Q K M F T R budget v r j n k C D u t X x h y z d A g gv
 (res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (original:derives G(obs Q M j(Succ n)C t X))(subj:derives G(readrow K n k u t x h y))(cls:derives G(readrow K n k u X z d A))
 (sort0:derives G(sorted(dst F T R)n D A g gv)):derives G(ty(dst F T R)n D y A).
Proof.
 pose(S0:=slots j n k C D u X x h y z d A g gv).
 eapply(ArithmeticFusedOperandStamp.proper G Q K M F T R budget v r j t S0 res prev(eq_reflexivity G j)).
 unfold state,S0;cbn[slots nth];apply and_intro;[exact geo|apply and_intro;[exact fit|apply and_intro;[exact original|apply and_intro;[exact subj|apply and_intro;assumption]]]].
Qed.

Theorem at_product G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))
 (geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (original:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(readrow K n k u f fr fh fn))(ra:derives G(readrow K n k u a ar ah an))
 (product:derives G(readrow K n k u(pi U V)xp dp P))(kids:derives G(fields K false n k u U V xp dp P l))(cls:derives G(readrow K n k u X z d A)):
 derives G(target M n D fn an(l 5)(l 6)A ca cb).
Proof.
 pose(prices:=ArithmeticFusedOperandApplicationFormation.components G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b xp dp P l res prev geo fit original kids).
 pose(result0:=ArithmeticFusedOperandApplicationFormation.classifier G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b z d A res prev geo fit original cls).
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res). pose(sz:=ArithmeticFusedPathDeclarationProductRanks.ksize res).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res). pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid res).
 pose(inc0:=ArithmeticFusedPathDeclarationProductRanks.incl res). pose(small:=ArithmeticFusedPathDeclarationProductRanks.qsize res).
 pose(ofn:=and_left _ _ _ original). pose(oa:=and_left _ _ _ (and_right _ _ _ original)).
 assert(dom:derives G(readrow K n k u U(l 1)(l 3)(l 5)))by field kids.
 assert(cod:derives G(readrow K(Succ n)(Succ k)(l 0)V(l 2)(l 4)(l 6)))by field kids.
 pose(normalU:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k u U(l 1)(l 3)(l 5)mk mm sz room dom).
 pose(normalV:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v(Succ n)(Succ k)(l 0)V(l 2)(l 4)(l 6)mk mm sz room cod).
 pose(argument:=operand G Q K M F T R budget v r j n k C D u a U ar ah an(l 1)(l 3)(l 5)ca av res prev geo fit oa ra dom(and_left _ _ _ prices)).
 pose(ty0:=and_left _ _ _ (and_left _ _ _ ofn)). pose(origbound:=and_right _ _ _ small).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 ty0)origbound)).
 pose(cc:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 ty0)(transitive _ _ _ _ origbound(increasing 1150 G v))).
 pose(dd:=ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ (and_left _ _ _ geo)cc).
 assert(eqP:derives G(Eq P(pi(l 5)(l 6))))by exact(and_left _ _ _ (and_right _ _ _ kids)).
 pose(pp:=left_equality _ _ _ _ eqP(transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ product))
  (transitive _ _ _ _ (and_right _ _ _ sz)(height_monotone 1150 1200 ltac:(lia)G v)))).
 eapply(ArithmeticFusedOperandApplicationGrade.product G Q M v n D(l 5)(l 6)ca av cb bv _ mm inc0 small room(and_left _ _ _ prices)(and_right _ _ _ prices)
 normalU normalV ltac:(field original)ltac:(field original)(transitive _ _ _ _ nn(increasing 1200 G v))dd pp).
 intros J e c cv m made;rewrite ArithmeticFusedPathDeclarationNeutralEndpoint.children_ren.
 pose(rs:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res). pose proof(m _ prev)as prev1;rewrite ArithmeticFusedOperandStamp.row_ren in prev1.
 pose proof(m _ ofn)as func;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticBinaryConstructors.binary_rename in func.
 pose proof(m _ product)as read0;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in read0.
 pose proof(m _ eqP)as shape;cbn[rename_formula]in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 assert(sortP:derives J(sorted(rename_parameters e M)(rn e n)(rn e D)(rn e P)c cv)).
 {pose(same:=symmetry _ _ _ shape);apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ made)];eqs|exact(and_right _ _ _ made)]. }
 pose(operator0:=operand J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e M)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)
 (rn e j)(rn e n)(rn e k)(rn e C)(rn e D)(rn e u)(rn e f)(pi(rn e U)(rn e V))(rn e fr)(rn e fh)(rn e fn)(rn e xp)(rn e dp)(rn e P)c cv rs prev1
 ltac:(lift m geo ArithmeticFusedOperandScene.scene_ren)(m _ fit)func ltac:(lift m rf ArithmeticCapturedBinderRows.row_ren)read0 sortP).
 pose proof(m _ (and_left _ _ _ (and_left _ _ _ prices)))as da;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in da.
 pose proof(m _ (and_left _ _ _ (and_right _ _ _ prices)))as db;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in db.
 pose proof(m _ (and_left _ _ _ result0))as dc;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in dc.
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact operator0];eqs|apply and_intro;[lift m argument ArithmeticTypedEnvironmentSyntax.typing_rename|apply and_intro;[exact da|apply and_intro;assumption]]].
Qed.
End ArithmeticFusedOperandNeutralChildren.
Print Assumptions ArithmeticFusedOperandNeutralChildren.at_product.
