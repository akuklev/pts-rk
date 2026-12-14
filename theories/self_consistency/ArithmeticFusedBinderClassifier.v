(** The original typing occurrence prices a nested application-free classifier at its retained substitution site. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticProjectedClassifierHistory ArithmeticAuxiliaryTypingConstructors ArithmeticCallBounds ArithmeticCapturedBinderRows
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedBinderClassifierRows ArithmeticBinderSkeletonCertified ArithmeticDevelopedNeutralRows ArithmeticTypingOffsetParameters ArithmeticTermTowerBounds ArithmeticCapturedBetaEndpoint ArithmeticFusedSymbolicVariableDepth ArithmeticCapturedBinderRead
 ArithmeticBinaryConstructors ArithmeticFactTransport.
Module ArithmeticFusedBinderClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation pi:=(binary TPi).
Local Abbreviation out:=ArithmeticDevelopedNeutralRows.output. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Ltac fee m H:=let v:=fresh in pose proof(m _ H)as v;cbn [rename_formula]in v;rewrite ArithmeticTermTowerBounds.iterate_rename in v;exact v.
Definition from_typing G K Q P v n k D u t T y x F (mk:derives G(conditions K))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))(cut:derives G(Le k n))(nu:derives G(nf P n u))(grammar:derives G(pure(normal_bound Q)T))
 (source:derives G(ty Q(Succ n)D t T))(actual:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;y;x]))
 (bs:derives G(Le(it 306 v)(syntax_bound K)))(ba:derives G(Le(it 306 v)(normal_bound K)))(go:out G K n k u T F):derives G F.
Proof.
 pose(fields:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field G (normal_bound Q)(normal_table Q) ArithmeticNormalizedProgram.Typing [Succ n;D;t;T]).
 pose(nn:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (fields 0 source))cn).
 pose(tt:=transitive _ _ _ _ (fields 3 source)cn).
 pose(uu:=ArithmeticAuxiliaryTypingConstructors.external_field G _ _ v Substitute[k;u;y;x]1 cs actual).
 eapply(ArithmeticProjectedClassifierHistory.origin G Q(Succ n)D t T F(ArithmeticTypedSourceTransfer.joint _ _ mq)source);intros J f Y m my nt.
 eapply(ArithmeticFusedBinderClassifierRows.fixed J(rename_parameters f K)Y(rename_parameters f P)(rn f(normal_bound Q))(rn f v)(rn f n)(rn f k)(rn f u)(rn f T)_
 ltac:(lift m mk conditions_rename)my ltac:(lift m mp conditions_rename)ltac:(lift m nu ArithmeticHereditaryNormalSyntax.normal_rename)nt (m _ (fields 3 source))ltac:(lift m grammar ArithmeticBinderSkeletonCertified.pure_rename)(m _ cut)
 (m _ nn)(m _ uu)(m _ tt)ltac:(fee m bs)ltac:(fee m ba)).
 intros L g z d next rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in rd;repeat rewrite rename_term_comp in rd.
 exact(go L _ z d(join _ _ _ _ _ m next)rd).
Qed.
Theorem on_path G K Q F T A v r n k C D u t X y x Z (mk:derives G(conditions K))(mq:derives G(conditions Q))(md:derives G(conditions(dst F T A)))
 (cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))(hit:derives G(site Q F r n k C D u))(formed:derives G(wf(dst F T A)n D))(grammar:derives G(pure(normal_bound Q)X))
 (source:derives G(ty Q(Succ n)C t X))(actual:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;y;x]))
 (bs:derives G(Le(it 306 v)(syntax_bound K)))(ba:derives G(Le(it 306 v)(normal_bound K)))(go:out G K n k u X Z):derives G Z.
Proof.
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ hit)).
 pose(ev:=imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ hit))formed).
 eapply(ArithmeticFusedSymbolicOffsetEvidence.open0 G Q F r n k C D u Z ev);intros J f V m point.
 pose(nu:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ point))).
 eapply(from_typing J(rename_parameters f K)(rename_parameters f Q)(rename_parameters f(dst F T A))(rn f v)(rn f n)(rn f k)(rn f C)(rn f u)(rn f t)(rn f X)(rn f y)(rn f x)_
 ltac:(lift m mk conditions_rename)ltac:(lift m mq conditions_rename)ltac:(lift m md conditions_rename)(m _ cs)(m _ cn)(m _ cut)nu ltac:(lift m grammar ArithmeticBinderSkeletonCertified.pure_rename)
 ltac:(lift m source ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(lift m actual fact_rename)ltac:(fee m bs)ltac:(fee m ba)).
 intros L g z d more rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in rd;repeat rewrite rename_term_comp in rd.
 exact(go L _ z d(join _ _ _ _ _ m more)rd).
Qed.
End ArithmeticFusedBinderClassifier.
Print Assumptions ArithmeticFusedBinderClassifier.on_path.
