(** Recover the raw substitution at a registered physical site and use its
    replayed step to purchase a compact subject read. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuerySource ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRootOperand ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedRegisteredTyping
 ArithmeticDevelopedPhysicalOperandSource ArithmeticDevelopedSingleSweepRead ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticDevelopedPhysicalCopyRules
 ArithmeticDevelopedPhysicalStructuralRules ArithmeticDevelopedPhysicalQueryMotive ArithmeticRankStampNodes ArithmeticParallelPassObservation
 ArithmeticDevelopedCompactPackage ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticTypedModelSyntax
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticCapturedBinderRows ArithmeticSubstitutionCrossModel ArithmeticUniformSweepSite.
Module ArithmeticDevelopedRegisteredSweepRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation room:=ArithmeticFusedSymbolicDeclarationRead.room.
Local Abbreviation read:=ArithmeticDevelopedCompactPackage.offer. Local Abbreviation edge:=ArithmeticParallelPassObservation.obs.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Lemma typed_raw G Q v n k D E u V t W physical B T goal
 (mq:derives G(conditions Q))(rep:derives G(ty Q n D u V))(src:derives G(ty Q(Succ n)E t W))
 (cut:derives G(Le k n))(size:derives G(Le(normal_bound Q)v))
 (mr:derives G(model B T(Succ B)))(sub:derives G(fact T(Succ B)Substitute[k;u;t;physical]))
 (go:forall J f,mv G J f->val J(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)(rn f physical)->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(room Q));intros J f R N H A more _ _ _ _ check.
 rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren in check.
 pose(Q1:=rm f Q);pose(M:=ArithmeticTypedModelSyntax.instance(room Q1)R N H A).
 eapply(ArithmeticDevelopedPhysicalOperandSource.typed_copy J Q1 M(rn f v)(rn f n)(rn f k)(rn f D)(rn f E)(rn f u)(rn f V)(rn f t)(rn f W)(rn f physical)(rn f B)(rn f T)_
   ltac:(lift more mq conditions_rename)check ltac:(apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover])
   ltac:(lift more rep ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(lift more src ArithmeticTypedEnvironmentSyntax.typing_rename)
   (more _ cut)(more _ size)ltac:(lift more mr model_rename)ltac:(lift more sub fact_rename)).
 intros L j next raw;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !rename_term_comp in raw.
 exact(go L _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)raw).
Qed.
Lemma substitution G X Z P w I U D V C oh th a t W l init il g h p n physical label
 (auth:derives G(grant X Z P w I U D V C oh th))(level:derives G(Eq n(w 3)))
 (node:derives G(reg X Z P w a t l init il W g h))(trail:track G p(a 4)init il n physical label):
 derives G(fact((box w)1)(Succ((box w)0))Substitute[w 4;w 5;t;physical]).
Proof.
 destruct trail as [[start last]past].
 pose(known:=ArithmeticDevelopedRootOperand.at_entry G X Z P w p a t W l init il g h n physical label
   (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ auth))))level node start last past).
 exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ known)))).
Qed.
Section Site.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_site t W l init il g h physical label z N goal
 (typed:derives G(ty Q(Succ n)(a 1)t W))(node:derives G(reg X Z P w address t l init il W g h))
 (trail:track G p(a 4)init il n physical label)(step:derives G(edge q n physical z))
 (mn:derives G(conditions N))(normal:derives G(nf N n z))(go:read G K n(w 4)(w 5)t physical z goal):derives G goal.
Proof.
 destruct ev as [[auth ready root decl res paid place my]level cash ih site es kids frm align cp post lhs rhs].
 pose(cp0:=substitution G X Z P w I U D V C oh th address t W l init il g h p n physical label auth level node trail).
 pose(iv:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 pose(rep:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ auth)).
 assert(rep0:derives G(ty Q n D(w 5)V))by(eapply ArithmeticFactTransport.transport;[|exact rep];repeat first[split|apply eq_reflexivity|apply symmetry;exact level|exact tt]).
 pose(place0:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place).
 pose(lim:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(size:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 rep0)lim).
 pose(machine:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 site))).
 eapply(typed_raw G Q v n(w 4)D(a 1)(w 5)V t W physical((box w)0)((box w)1)goal
   (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))rep0 typed
   (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ place0)))lim
   (and_left _ _ _ (ArithmeticDevelopedRegisteredOperandCopy.copies iv))cp0).
 intros J f more raw.
 eapply(ArithmeticDevelopedSingleSweepRead.at_normal J(rm f K)(rm f N)(rn f v)(rr f q)(rn f n)(rn f(w 4))(rn f(w 5))(rn f t)(rn f physical)(rn f z)_ raw (more _ size)
  ltac:(lift more machine ArithmeticParallelPassObservation.frame_rename)ltac:(lift more step ArithmeticParallelPassObservation.obs_rename)
  ltac:(lift more mn conditions_rename)ltac:(lift more normal ArithmeticHereditaryNormalSyntax.normal_rename)
  ltac:(lift more (ArithmeticFusedPathDeclarationProductRanks.compact res) conditions_rename)ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren)).
 intros L j script next rec;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in rec.
 exact(go L _ script(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)rec).
Qed.
End Site.
End ArithmeticDevelopedRegisteredSweepRead.
Print Assumptions ArithmeticDevelopedRegisteredSweepRead.at_site.
