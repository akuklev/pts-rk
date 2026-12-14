(** The original selected variable pays the beta at its physical copy,
    independently of the checker used for the sweep. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankStampNodes ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticOffsetGradeRecovery ArithmeticOriginalApplicationOccurrences ArithmeticLiftedPassProgram
 ArithmeticLiftedPassConstructors ArithmeticFusedSelectedIndexedPosition ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedSelectedQuerySource
 ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy ArithmeticDevelopedFiringDecrease ArithmeticDevelopedTerminalOffset ArithmeticDevelopedSelectedZero
 ArithmeticDevelopedSelectedContractum ArithmeticDevelopedOffsetContractum ArithmeticDevelopedOffsetLambda ArithmeticDevelopedNormalClass
 ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyInterface ArithmeticDevelopedOffsetInduction ArithmeticUniformStampObservers ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedTerminalContractum.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation facts:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation chosen:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation lambda:=(ArithmeticFusedOccurrenceCopyHead.shape true). Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.contractum.
Lemma observation_with_raw G X Z P w Q U D V T oh th N E b c n y f x C o uf l B
 (grant:derives G(facts X Z P w Q U D V T oh th))(at0:derives G(anchor X P w N E b c n y))(old:derives G(orig X N E f x C o))
 (pick:derives G(chosen(box w)c f))(head:derives G(lambda(w 5)))(fixT:derives G(Eq uf y))(fixL:derives G(Eq l(w 6)))
 (go:forall K z W A R bound,ArithmeticSourceModelWitnesses.extends G K z->
 derives K(ArithmeticCheckerFacts.model bound R(Succ bound))->
 derives K(ArithmeticRankedRedexCases.model_at(ArithmeticOffsetGradeRecovery.table W A R(Succ bound)))->
 derives K(ArithmeticRankedRedexCases.entry(ArithmeticOffsetGradeRecovery.table W A R(Succ bound))Zero(rn z n)(rn z uf)(rn z l)(rn z(w 7))(rn z oh))->
 derives K(ArithmeticFusedOccurrenceCopyInterface.reading(ArithmeticOffsetGradeRecovery.table W A R(Succ bound))(rn z n)(rn z uf)(rn z l)(rn z(o 3))(rn z(o 5)))->
 derives K(rename_formula z B)):derives G B.
Proof.
 pose(Nsmall:=ArithmeticRankStampNodes.visible G(obs X)N E f(binary TPi(o 0)(o 1))0(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ old)))).
 eapply(ArithmeticDevelopedSelectedZero.at_depth_with_raw G X Z P w Q U D V T oh th N E b n y uf l _ grant(and_right _ _ _ at0)Nsmall fixT fixL).
 intros K z W R bound A mv raw model row.
 pose(v:=rr z w). pose(Y:=rx z X). pose(dest:=ArithmeticOffsetGradeRecovery.table W A R(Succ bound)).
 pose proof(mv _ grant)as granted;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in granted.
 assert(check:derives K(ArithmeticDevelopedSourceChecks.models Y v))by(field granted).
 pose proof(mv _ at0)as loc;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in loc.
 pose proof(mv _ old)as original;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in original.
 assert(ch:derives K(chosen(box v)(rn z c)(rn z f)))by(lift mv pick ArithmeticFusedOccurrenceCopyChoice.picked_ren).
 pose(known:=ArithmeticDevelopedTerminalOffset.at_operand K Y _ v dest _ _ _ _ _ _ _ _ _ _ (rn z uf)(rn z l)Zero(rn z n)(rn z(w 7))(rn z oh)
 ltac:(field granted)(and_left _ _ _ check)model(and_right _ _ _ (and_right _ _ _ check))ltac:(field granted)ltac:(field granted)loc original ch
 ltac:(lift mv head ArithmeticFusedOccurrenceCopyHead.shape_ren)(mv _ fixT)(mv _ fixL)row).
 exact(go K z W A R bound mv raw model row known).
Qed.
Lemma observation G X Z P w Q U D V T oh th N E b c n y f x C o uf l B
 (grant:derives G(facts X Z P w Q U D V T oh th))(at0:derives G(anchor X P w N E b c n y))(old:derives G(orig X N E f x C o))
 (pick:derives G(chosen(box w)c f))(head:derives G(lambda(w 5)))(fixT:derives G(Eq uf y))(fixL:derives G(Eq l(w 6)))
 (go:forall K z W A R depth,ArithmeticSourceModelWitnesses.extends G K z->
 derives K(ArithmeticRankedRedexCases.model_at(ArithmeticOffsetGradeRecovery.table W A R depth))->
 derives K(ArithmeticRankedRedexCases.entry(ArithmeticOffsetGradeRecovery.table W A R depth)Zero(rn z n)(rn z uf)(rn z l)(rn z(w 7))(rn z oh))->
 derives K(ArithmeticFusedOccurrenceCopyInterface.reading(ArithmeticOffsetGradeRecovery.table W A R depth)(rn z n)(rn z uf)(rn z l)(rn z(o 3))(rn z(o 5)))->
 derives K(rename_formula z B)):derives G B.
Proof.
 eapply(observation_with_raw G X Z P w Q U D V T oh th N E b c n y f x C o uf l B grant at0 old pick head fixT fixL).
 intros K z W A R bound mv _ model row known;exact(go K z W A R(Succ bound)mv model row known).
Qed.
Theorem at_selection G X Z P w Q U D V T oh th N E b c n y f x C o uf l ux r q level u a
 (grant:derives G(facts X Z P w Q U D V T oh th))(at0:derives G(anchor X P w N E b c n y))(old:derives G(orig X N E f x C o))
 (pick:derives G(chosen(box w)c f))(head:derives G(lambda(w 5)))(fixT:derives G(Eq uf y))(fixL:derives G(Eq l(w 6)))
 (qm:derives G(tables q))(step:derives G(seen q level(app uf ux)(tag(o 5)l r)u a)):derives G(run q level uf ux l r u a(o 3)).
Proof.
 eapply(observation G X Z P w Q U D V T oh th N E b c n y f x C o uf l _ grant at0 old pick head fixT fixL).
 intros K z W A R depth mv model row known;rewrite ArithmeticDevelopedSelectedContractum.ren.
 pose(dest:=ArithmeticOffsetGradeRecovery.table W A R depth).
 eapply(ArithmeticDevelopedSelectedContractum.at_call K dest(rr z q)(rn z n)(rn z level)(rn z uf)(rn z ux)(rn z l)(rn z r)(rn z(o 5))(rn z u)(rn z a)
 (rn z(w 7))(rn z oh)(rn z(o 3))(rn z(o 5))model row known).
 - unfold tables in qm|-*;lift mv qm ArithmeticLiftedPassProgram.model_ren.
 - pose proof(mv _ step)as e;unfold seen in e;rewrite ArithmeticLiftedPassProgram.fact_ren,ArithmeticBinaryConstructors.binary_rename in e.
   unfold tag in e|-*;rewrite !ArithmeticCallSyntax.pair_rename in e;exact e.
Qed.
Theorem after_offsets G X Z P w Q U D V T oh th N E b c n y f x C o uf l p m F L ux r k q level u a
 (grant:derives G(facts X Z P w Q U D V T oh th))(at0:derives G(anchor X P w N E b c n y))(old:derives G(orig X N E f x C o))
 (pick:derives G(chosen(box w)c f))(head:derives G(lambda(w 5)))(fixT:derives G(Eq uf y))(fixL:derives G(Eq l(w 6)))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(src:ArithmeticDevelopedOffsetInduction.bounds G p n uf l)(dst:ArithmeticDevelopedOffsetInduction.bounds G p m F L)
 (route:derives G(ArithmeticDevelopedOffsetPrefix.path p(ArithmeticFusedOccurrenceCopyTree.key n uf l)(ArithmeticFusedOccurrenceCopyTree.key m F L)))
 (qm:derives G(tables q))(step:derives G(seen q level(app F ux)(tag k L r)u a)):derives G(run q level F ux L r u a(o 3)).
Proof.
 eapply(observation G X Z P w Q U D V T oh th N E b c n y f x C o uf l _ grant at0 old pick head fixT fixL).
 intros K z W A R depth mv model row known;rewrite ArithmeticDevelopedSelectedContractum.ren.
 pose(dest:=ArithmeticOffsetGradeRecovery.table W A R depth).
 pose proof(mv _ route)as path;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in path.
 eapply(ArithmeticDevelopedOffsetContractum.at_call K(rr z p)W A R depth(rr z q)(rn z n)(rn z uf)(rn z l)(rn z m)(rn z F)(rn z L)(rn z ux)(rn z r)(rn z k)(rn z level)(rn z u)(rn z a)(rn z(o 3))(rn z(o 5)));
 [lift mv mp ArithmeticUniformStampObservers.models_ren|exact model|exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ mv src)|
 exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ mv dst)|exact path|apply and_intro;[eapply ArithmeticDevelopedNormalClass.pack;exact row|exact known]| |].
 - unfold tables in qm|-*;lift mv qm ArithmeticLiftedPassProgram.model_ren.
 - pose proof(mv _ step)as e;unfold seen in e;rewrite ArithmeticLiftedPassProgram.fact_ren,ArithmeticBinaryConstructors.binary_rename in e.
   unfold tag in e|-*;rewrite !ArithmeticCallSyntax.pair_rename in e;exact e.
Qed.
End ArithmeticDevelopedTerminalContractum.
Print Assumptions ArithmeticDevelopedTerminalContractum.at_selection.
Print Assumptions ArithmeticDevelopedTerminalContractum.after_offsets.
