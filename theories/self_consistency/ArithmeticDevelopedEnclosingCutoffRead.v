(** Buy the earlier domain reading from the original application and recover its function head from the physical copy. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import
 StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticBinaryConstructors ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula ArithmeticFactTransport ArithmeticDevelopedCertifiedShift ArithmeticShiftNodeView
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticHereditaryNormalSetup
 ArithmeticRankedLookupInterfaces ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticDevelopedRestoredClassifier ArithmeticDevelopedPhysicalOperandDomain ArithmeticDevelopedGapPrice
 ArithmeticDevelopedProductEndpointQuery ArithmeticDevelopedSweepPriceQuery
 ArithmeticDevelopedDeclaredComponentGrades ArithmeticHereditaryNormalSyntax
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandStamp ArithmeticFusedOperandScene
 ArithmeticFusedSymbolicOffsetRoot ArithmeticTypingRowDescent ArithmeticSelectedStampWitness
 ArithmeticUniformRankedNodes ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceTransfer ArithmeticTypingOffsetParameters ArithmeticCapturedBetaEndpoint
 ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticDevelopedCompactPackage
 ArithmeticFusedOccurrenceCopyChoice ArithmeticTypedShiftLambda ArithmeticFusedOccurrenceCopyHead
 ArithmeticDomainSyntax ArithmeticDevelopedEnclosingBodyOrigin ArithmeticLiftedPassAgreementEffects
 ArithmeticOccurrenceCopyCarrier ArithmeticDevelopedEnclosingCutoffLift.

Module ArithmeticDevelopedEnclosingCutoffRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
 Local Abbreviation adj:=ArithmeticSourceStageSelection.compose.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation pi:=(binary TPi).  Local Abbreviation lam:=(binary TLam).
Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product. Local Abbreviation wk:=ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
 Local Abbreviation form:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation bank:=ArithmeticTypedSourceTransfer.models. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation rm:=rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation keep:=ArithmeticFusedOccurrenceCopySweepCode.keeps.
Local Abbreviation priceq:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded.
Local Ltac lift h m rule:=let a:=fresh in pose proof(m _ h)as a;rewrite rule in a;exact a.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].

Local Lemma projected_shift G W R k A B U V (md:derives G(model W R(Succ W)))(sh:derives G(raw R(Succ W)Shift[k;pi A B;pi U V])):
 derives G(raw R(Succ W)Shift[k;A;U]).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 W);[|exact(ArithmeticShiftNodeView.node_view G ArithmeticBinaryConstructors.PiNode W R k A B(pi U V)md sh)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticCheckerFacts.fact_rename.
 match goal with |-derives (?C::?L) _=>pose(info:=here L C);pose proof(and_left _ _ _ info)as hh end.
 unfold ArithmeticClauseFormula.up in hh;rewrite ArithmeticBinaryConstructors.binary_rename in hh.
 pose(eq:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ hh).
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ info))];eqs.
Qed.
Lemma original_product G k L H cod W C (whole:derives G(wk k(pi(pi L H)cod)(pi W C))):derives G(prod W).
Proof.
 eapply ArithmeticDevelopedCertifiedShift.open_witness;[exact whole|].
 intros J f R more data;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren.
 rewrite !ArithmeticBinaryConstructors.binary_rename in data.
 pose(B:=ArithmeticDevelopedCertifiedShift.size(rn f k)(pi(pi(rn f L)(rn f H))(rn f cod))(pi(rn f W)(rn f C))).
 pose(domain:=projected_shift J B R(rn f k)(pi(rn f L)(rn f H))(rn f cod)(rn f W)(rn f C)(and_left _ _ _ data)(and_right _ _ _ data)).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 B);[|exact(ArithmeticShiftNodeView.node_view J ArithmeticBinaryConstructors.PiNode B R(rn f k)(rn f L)(rn f H)(rn f W)(and_left _ _ _ data)domain)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren.
 eapply ArithmeticFusedPathDeclarationRecoveredProduct.put;eapply and_left;apply here.
Qed.

Lemma purchased G Q K v n k D E u fn W C A B code goal
 (mq:derives G(conditions Q))(mk:derives G(conditions K))(room:derives G(Le(normal_bound Q)v))(cash:derives G(funded v K))
 (replacement:derives G(ty Q n D u(pi A B)))(caller:derives G(ty Q(Succ n)E fn(pi W C)))(formed:derives G(ty Q(Succ n)E W(unary TSort code)))
 (cut:derives G(Le k n))(link:derives G(wk k(pi A B)(pi W C)))(use:ArithmeticDevelopedGapPrice.output G K n k u W A goal):derives G goal.
Proof.
 eapply(ArithmeticDevelopedRestoredClassifier.supply G Q goal);intros J f H more mh wide radius.
 pose proof(more _ replacement)as repl;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in repl.
 pose proof(more _ caller)as op;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in op.
 pose proof(more _ formed)as sort0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in sort0.
 pose proof(more _ link)as whole;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!ArithmeticBinaryConstructors.binary_rename in whole.
 eapply(ArithmeticDevelopedPhysicalOperandDomain.from_product J(rm f Q)H(rm f K)(rn f v)(rn f n)(rn f k)(rn f D)(rn f E)(rn f u)(rn f fn)(rn f W)(rn f C)(rn f A)(rn f B)(unary TSort(rn f code))_
  ltac:(lift mq more conditions_rename)mh ltac:(lift mk more conditions_rename)wide radius repl op sort0(more _ cut)whole(more _ room)ltac:(lift cash more ArithmeticDevelopedCompactPackage.funded_ren)).
 intros L g d next r;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in r.
 exact(use L _ d(adj _ _ _ _ _ more next)r).
Qed.

Theorem at_domain G X K F T R budget v ctrl n k E D u W C L H cod fn x code Y ca i cb j p t l y b ann body
 (Q:=obs X)(M:=dst F T R)(rs:res G Q K M F T R budget v ctrl)
 (paid:derives G(stamp Q K M F v ctrl(ord Q)))(site:derives G(scene Q F v ctrl n k E D u))
 (mk:derives G(conditions K))(room:derives G(Le(normal_bound Q)v))(cash:derives G(funded v K))
 (repl:derives G(ty Q n D u(pi(pi L H)cod)))(op:derives G(ty Q(Succ n)E fn(pi W C)))(sort0:derives G(ty Q(Succ n)E W(unary TSort code)))
 (argument:derives G(ty Q(Succ n)E x W))(cut:derives G(Le k n))(link:derives G(wk k(pi(pi L H)cod)(pi W C)))
 (ym:derives G(bank Y))(decl:derives G(form Y n D L H ca i cb j))
 (issued:derives G(priceq Q(Succ n)E p n W t l(pair y b)))(step:derives G(keep p n t l y b))(head:derives G(Eq y(lam ann body))):
 derives G(read(pars p)n y b i j).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs)).
 pose(nf0:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs argument).
 pose(product:=original_product G k L H cod W C link).
 eapply(purchased G Q K v n k D E u fn W C(pi L H)cod code _ mq mk room cash repl op sort0 cut link).
 intros J f script more fixed;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose proof(more _ issued)as source;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in source.
 pose proof(more _ head)as fn0;cbn[rename_formula]in fn0;rewrite ArithmeticBinaryConstructors.binary_rename in fn0.
 rewrite ArithmeticBinaryConstructors.binary_rename in fixed.
 exact(ArithmeticDevelopedProductEndpointQuery.answer J(rx f X)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f ctrl)(rn f n)(rn f k)
   (rn f E)(rn f D)(rn f u)(rn f W)(rn f code)(pi(rn f L)(rn f H))script(rn f L)(rn f H)(rm f Y)(rn f ca)(rn f i)(rn f cb)(rn f j)(rr f p)
   (rn f t)(rn f l)(rn f y)(rn f b)(rn f ann)(rn f body)
   (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs)
   ltac:(lift paid more ArithmeticFusedOperandStamp.row_ren)ltac:(lift site more ArithmeticFusedOperandScene.scene_ren)
   ltac:(pose proof(more _ sort0)as hf;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in hf;exact hf)
   ltac:(lift nf0 more ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift product more ArithmeticFusedPathDeclarationRecoveredProduct.product_ren)
   fixed ltac:(lift ym more ArithmeticTypedSourceTransfer.models_rename)ltac:(lift decl more ArithmeticRankedLookupInterfaces.grades_ren)
   source fn0 ltac:(lift step more ArithmeticFusedOccurrenceCopySweepCode.keeps_ren)).
Qed.
End ArithmeticDevelopedEnclosingCutoffRead.
Print Assumptions ArithmeticDevelopedEnclosingCutoffRead.original_product.
Print Assumptions ArithmeticDevelopedEnclosingCutoffRead.at_domain.

Module ArithmeticDevelopedEnclosingCutoffHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.

Local Abbreviation pi:=(binary TPi).
 Local Abbreviation wk:=ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
 Local Abbreviation form:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation bank:=ArithmeticTypedSourceTransfer.models. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation rm:=rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation keep:=ArithmeticFusedOccurrenceCopySweepCode.keeps.
Local Abbreviation priceq:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded.
Local Ltac lift h m rule:=let a:=fresh in pose proof(m _ h)as a;rewrite rule in a;exact a.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].

Lemma at_function G X K F T R budget v ctrl n k E D u W C L H cod fn x code Y ca i cb j p t l y b
 (Q:=obs X)(M:=dst F T R)(rs:res G Q K M F T R budget v ctrl)
 (paid:derives G(stamp Q K M F v ctrl(ord Q)))(site:derives G(scene Q F v ctrl n k E D u))
 (mk:derives G(conditions K))(room:derives G(Le(normal_bound Q)v))(cash:derives G(funded v K))
 (repl:derives G(ty Q n D u(pi(pi L H)cod)))(op:derives G(ty Q(Succ n)E fn(pi W C)))(sort0:derives G(ty Q(Succ n)E W(unary TSort code)))
 (argument:derives G(ty Q(Succ n)E x W))(cut:derives G(Le k n))(link:derives G(wk k(pi(pi L H)cod)(pi W C)))
 (ym:derives G(bank Y))(decl:derives G(form Y n D L H ca i cb j))
 (issued:derives G(priceq Q(Succ n)E p n W t l(pair y b)))(step:derives G(keep p n t l y b))(head:derives G(ArithmeticFusedOccurrenceCopyHead.shape true y)):
 derives G(read(pars p)n y b i j).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 y);[|exact head].
 unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 match goal with |-derives (?head0::?context0) _=>pose(f:=fun z=>2+z);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G y head0);pose(J:=head0::context0);pose(body:=here context0 head0) end.
 eapply(ArithmeticDevelopedEnclosingCutoffRead.at_domain J(rx f X)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f ctrl)(rn f n)(rn f k)
    (rn f E)(rn f D)(rn f u)(rn f W)(rn f C)(rn f L)(rn f H)(rn f cod)(rn f fn)(rn f x)(rn f code)(rm f Y)(rn f ca)(rn f i)(rn f cb)(rn f j)(rr f p)(rn f t)(rn f l)(rn f y)(rn f b)(Var 1)(Var 0)).
 - exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs).
 - lift paid m ArithmeticFusedOperandStamp.row_ren.
 - lift site m ArithmeticFusedOperandScene.scene_ren.
 - lift mk m conditions_rename.
 - exact(m _ room).
 - lift cash m ArithmeticDevelopedCompactPackage.funded_ren.
 - pose proof(m _ repl)as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - pose proof(m _ op)as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - pose proof(m _ sort0)as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - lift argument m ArithmeticTypedEnvironmentSyntax.typing_rename.
 - exact(m _ cut).
 - pose proof(m _ link)as h;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - lift ym m ArithmeticTypedSourceTransfer.models_rename.
 - lift decl m ArithmeticRankedLookupInterfaces.grades_ren.
 - pose proof(m _ issued)as h;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in h;exact h.
 - lift step m ArithmeticFusedOccurrenceCopySweepCode.keeps_ren.
 - exact body.
Qed.
Theorem earlier_head G (b:nat->term) x e t l ann body hd fee al0 bl0 a c up al bl
 (machine:derives G(ArithmeticLiftedPassAgreementEffects.valid b))
 (packet:derives G(ArithmeticDevelopedEnclosingBodyOrigin.retained b x e t l ann body hd fee al0 bl0 a c up al bl))
 (picked:derives G(ArithmeticFusedOccurrenceCopyChoice.picked(ArithmeticOccurrenceCopyCarrier.fields(b 3)(b 2)(b 5)(b 4))(Succ Zero)c))
 (value:derives G(ArithmeticFusedOccurrenceCopyHead.shape true body)):
 derives G(ArithmeticFusedOccurrenceCopyHead.shape true x).
Proof.
 pose(same:=ArithmeticDevelopedEnclosingCutoffLift.selected_image G b x e t l ann body hd fee al0 bl0 a c up al bl machine packet picked).
 exact(ArithmeticTypedShiftLambda.reflect G(b 3)(b 2)Zero x up(and_left _ _ _ (and_right _ _ _ machine))
   (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ packet)))(ArithmeticTypedShiftLambda.shape_equal G body up(and_left _ _ _ same)value)).
Qed.
End ArithmeticDevelopedEnclosingCutoffHead.
Print Assumptions ArithmeticDevelopedEnclosingCutoffHead.earlier_head.
Print Assumptions ArithmeticDevelopedEnclosingCutoffHead.at_function.
