(** Charge a registered raw term to the original source model and replay
    it for the duration of the selected operand's independently recorded
    history. The source window supplies the comparison tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuerySource ArithmeticDevelopedRegisteredChildren
 ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedRegisteredTyping ArithmeticDevelopedRegisteredSweepRead ArithmeticDevelopedJoinedWindowRead
 ArithmeticProjectedRawInput ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticParallelPassBounds ArithmeticParallelPassObservation
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticDevelopedPhysicalCopyRules
 ArithmeticDevelopedPhysicalStructuralRules ArithmeticDevelopedPhysicalQueryMotive ArithmeticRankStampNodes ArithmeticUniformSweepSite
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticDevelopedCompactPackage ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticSourceLocations ArithmeticSourcePremiseInduction ArithmeticLambdaWorkerProfile ArithmeticTermTowerBounds.
Module ArithmeticDevelopedRegisteredHistoryRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation read:=ArithmeticDevelopedCompactPackage.offer. Local Abbreviation edge:=ArithmeticParallelPassObservation.obs.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation end0:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation path p n t z r:=(ArithmeticLambdaWorkerProfile.prefix(p 0)(p 5)n t z r).

Record history G Q v n operand answer:=History {
 tower:nat->term; stage:ArithmeticSourceLocations.location; limit:term; duration:term; remainder:term;
 tables:nat->term; observer:nat->term; normalizer:parameters;
 source_window:win G tower stage limit v;
 source_width:derives G(Le(normal_bound Q)(src stage));
 within_window:derives G(Le duration limit); positive:derives G(Eq duration(Succ remainder));
 supplied:derives G(ready(end0 v)tables);
 observed:derives G(frame observer); steps:derives G(path observer n operand answer duration);
 checked:derives G(conditions normalizer); terminal:derives G(nf normalizer n answer) }.
Arguments History {G Q v n operand answer}.
Lemma later G Q v n operand answer (h:history G Q v n operand answer) J f (more:mv G J f):
 history J(rm f Q)(rn f v)(rn f n)(rn f operand)(rn f answer).
Proof.
 destruct h as [e mid len rounds rest pass q N w bound time pos tab mq walk mn normal].
 refine(History (ArithmeticSourcePremiseInduction.acted f e)(ArithmeticSourceLocations.moved f mid)(rn f len)(rn f rounds)(rn f rest)(act f pass)(rr f q)(rm f N)
   (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w)_ (more _ time)(more _ pos)_ _ _ _ _).
 - pose proof(more _ bound)as b;cbn[rename_formula]in b;rewrite ArithmeticProjectedNormalSweeps.source_ren in b;exact b.
 - pose proof(more _ tab)as t;rewrite ArithmeticParallelPassBounds.ready_rename in t;unfold end0 in t;rewrite ArithmeticTermTowerBounds.iterate_rename in t;exact t.
 - lift more mq ArithmeticParallelPassObservation.frame_rename.
 - lift more walk ArithmeticLambdaWorkerProfile.prefix_rename.
 - lift more mn conditions_rename.
 - lift more normal ArithmeticHereditaryNormalSyntax.normal_rename.
Qed.
Arguments later {G Q v n operand answer} _ {J f} _.
Definition original G e mid len v used rest pass q N n operand answer
 (w:win G e mid len v)(time:derives G(Le used len))(pos:derives G(Eq used(Succ rest)))(tab:derives G(ready(end0 v)pass))
 (mq:derives G(frame q))(walk:derives G(path q n operand answer used))(mn:derives G(conditions N))(norm:derives G(nf N n answer)):
 history G(ArithmeticSourceLocations.at_model mid)v n operand answer.
Proof. exact(History e mid len used rest pass q N w(ArithmeticProjectedSweepWindow.source_bound _ _ _ _ _ w)time pos tab mq walk mn norm). Qed.
Section Site.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_site t W l init il g h physical label first operand right answer goal
 (typed:derives G(ty Q(Succ n)(a 1)t W))(node:derives G(reg X Z P w address t l init il W g h))
 (trail:track G p(a 4)init il n physical label)(step:derives G(edge q n physical first))(child:derives G(edge q n operand right))
 (meet:derives G(Eq first right))(paid:history G Q v n operand answer)(go:read G K n(w 4)(w 5)t physical answer goal):derives G goal.
Proof.
 destruct ev as [[auth yes root decl res paid0 place my]level money ih site es kids frm align cp post lhs rhs].
 destruct paid as [e mid len used prior pass c N win0 bound time pos tab mc steps mn norm].
 pose(cp0:=ArithmeticDevelopedRegisteredSweepRead.substitution G X Z P w I U D V C oh th address t W l init il g h p n physical label auth level node trail).
 pose(iv:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 pose(rep:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ auth)).
 assert(rep0:derives G(ty Q n D(w 5)V))by(eapply ArithmeticFactTransport.transport;[|exact rep];repeat first[split|apply eq_reflexivity|apply symmetry;exact level|exact tt]).
 pose(place0:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place).
 pose(size:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 rep0)bound).
 pose(machine:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 site))).
 eapply(ArithmeticDevelopedRegisteredSweepRead.typed_raw G Q(src mid)n(w 4)D(a 1)(w 5)V t W physical((box w)0)((box w)1)goal
   (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))rep0 typed
   (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ place0)))bound
   (and_left _ _ _ (ArithmeticDevelopedRegisteredOperandCopy.copies iv))cp0).
 intros J f more raw;rewrite ArithmeticProjectedNormalSweeps.source_ren in raw.
 pose(w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more win0).
 pose proof(more _ size)as nn;cbn[rename_formula]in nn;rewrite ArithmeticProjectedNormalSweeps.source_ren in nn.
 pose proof(more _ tab)as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold end0 in tb;rewrite ArithmeticTermTowerBounds.iterate_rename in tb.
 eapply(ArithmeticDevelopedJoinedWindowRead.from_operand J _ (ArithmeticSourceLocations.moved f mid)(rn f len)(rn f v)(act f pass)(rm f K)(rm f N)(rr f c)(rr f q)(rn f n)(rn f(w 4))(rn f(w 5))(rn f t)(rn f physical)
   (rn f operand)(rn f first)(rn f right)(rn f answer)(rn f used)(rn f prior)_ w1 (more _ time)(more _ pos)tb nn raw
   ltac:(lift more mc ArithmeticParallelPassObservation.frame_rename)ltac:(lift more machine ArithmeticParallelPassObservation.frame_rename)
   ltac:(lift more step ArithmeticParallelPassObservation.obs_rename)ltac:(lift more child ArithmeticParallelPassObservation.obs_rename)(more _ meet)
   ltac:(lift more steps ArithmeticLambdaWorkerProfile.prefix_rename)ltac:(lift more mn conditions_rename)ltac:(lift more norm ArithmeticHereditaryNormalSyntax.normal_rename)
   ltac:(lift more (ArithmeticFusedPathDeclarationProductRanks.compact res) conditions_rename)ltac:(lift more money ArithmeticDevelopedCompactPackage.funded_ren)).
 intros L j script next rec;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in rec.
 exact(go L _ script(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)rec).
Qed.
End Site.
End ArithmeticDevelopedRegisteredHistoryRead.
Print Assumptions ArithmeticDevelopedRegisteredHistoryRead.at_site.
