(** A nonapplication at either child of a registered caller obtains its
    signed grade from that caller. For a beta returning its argument the
    remaining branch has an application at the original right child. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSourceModelWitnesses
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticOccurrenceRouteAlternatives
 ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticSelectedLambdaComparison
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse
 ArithmeticFusedPathDeclarationNestedLambda ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticRankedLookupInterfaces ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSetup ArithmeticLiftedPassConstructors ArithmeticOccurrenceCopyDescent ArithmeticDevelopedSourcePolicy
 ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkWitness ArithmeticLiftedPassFunctionality ArithmeticDevelopedNormalArgument ArithmeticProjectedRawInput ArithmeticHereditaryNormalSyntax ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticSelectedStampLeaves ArithmeticDevelopedDeclarationLink ArithmeticDevelopedSelectedLeafClassifier ArithmeticTreeDeductions
 ArithmeticDevelopedRootOperand ArithmeticDevelopedOperandHeadCases ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedSelectedLeafPrices
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopyTree
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticOffsetSubstitutionSetup ArithmeticFusedSelectedPathStart.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedCopiedOperandPrices ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedOperandStamp ArithmeticTypingRowDescent ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicOffsetRoot
 ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticArgumentPruning ArithmeticDevelopedFiringDecrease ArithmeticDevelopedOffsetContractum
 ArithmeticLiftedPassFunctionality ArithmeticLiftedPassProgram.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredLeafClock ArithmeticDevelopedRegisteredCallerGrades ArithmeticDevelopedDeclaredComponentGrades
 ArithmeticOriginalApplicationOccurrences ArithmeticOrderDeductions ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource
 ArithmeticRankedRedexProgram ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedRegisteredBeta ArithmeticUniformContractumSupply
 ArithmeticDevelopedSelectedOperandIdentity ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticLiftedPassStorage ArithmeticFusedSymbolicRecursiveTyping.
Module ArithmeticDevelopedRegisteredCallerLeaf.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality EAProofTactics.TransportLift.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation cfg:=ArithmeticHereditaryNormalSetup.conditions.
Local Abbreviation sig0:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation prices:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation register:=ArithmeticFusedSelectedIndexedQuery.contents.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps. Local Abbreviation grid:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation edge:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation iv:=ArithmeticDevelopedRegisteredOperandCopy.at_grant.
Local Ltac part H := ea_project H.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation srt:=(unary TSort). Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rm:=ArithmeticHereditaryNormalSetup.rename_parameters.

Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation app:=(binary TApp).
Local Abbreviation pi0:=(binary TPi). Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation clocks:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation core R P:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked
 (ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate P)R)R)).
Lemma source_depth G X Z P w Q U0 D V C oh th (addr:fs) p n t U l u m g h raw label
 (auth:derives G(grant X Z P w Q U0 D V C oh th))(level:derives G(Eq n(w 3)))(root:derives G(Eq(w 0)(Succ(w 3))))
 (reg:derives G(register X Z P w(addr 0)(addr 1)(addr 2)(addr 3)(addr 4)(addr 5)t l u m U g h))
 (first:bd G p(addr 4)u m)(last:bd G p n raw label)(past:derives G(path p(key(addr 4)u m)(key n raw label))):
 derives G(Eq(addr 0)(Succ n)).
Proof.
 assert(funding:derives G(ArithmeticFusedSelectedPathStart.funded X P w))by part auth.
 pose(pt:=ArithmeticDevelopedRootOperand.at_entry G X Z P w p addr t U l u m g h n raw label(and_left _ _ _ funding)level reg first last past).
 exact(transitivity _ _ _ _ (and_left _ _ _ pt)(transitivity _ _ _ _ root(successor _ _ _ (symmetry _ _ _ level)))).
Qed.
Theorem at_argument G X Z P w Q U0 D V C oh th (addr:fs) p n fn x C0 o u m raw label q y c Aout Bout
 K F ST SR budget v r k D0 u0 z script L H Y a i b j (P0:=obs X)(M:=dst F ST SR)(E:=addr 1)
 (auth:derives G(grant X Z P w Q U0 D V C oh th))(level:derives G(Eq n(w 3)))(root:derives G(Eq(w 0)(Succ(w 3))))
 (caller:derives G(origin X(addr 0)E fn x C0 o))
 (reg:derives G(register X Z P w(addr 0)E(addr 2)(addr 3)(addr 4)(addr 5)x(o 12)u m(o 0)(o 3)(o 13)))
 (first:bd G p(addr 4)u m)(last:bd G p n raw label)(past:derives G(path p(key(addr 4)u m)(key n raw label)))
 (nonapp:derives G(Not(shape false x)))(tables:derives G(grid q))(op:derives G(seen q n raw label y c))(fired:derives G(Eq y(lam Aout Bout)))
 (syntax:derives G(ArithmeticCheckerFacts.model(q 3)(q 2)(Succ(q 3))))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(link:derives G(ArithmeticDevelopedDeclarationLink.declared P0(w 3)(w 4)(w 1)V))
 (res:sup G P0 K M F ST SR budget v r)(paid:derives G(stamp P0 K M F v r(ord P0)))
 (place:derives G(scene P0 F v r n k E D0 u0))(actual:derives G(row K n k u0(o 0)z script(pi L H)))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(after:derives G(prices Y n D0 L H a i b j))
 (machine:derives G(ArithmeticUniformStampObservers.models p))(pass:derives G(keeps p n raw label y c)):derives G(rd(pars p)n y c i j).
Proof.
 pose(depth:=source_depth G X Z P w Q U0 D V C oh th addr p n x(o 0)(o 12)u m(o 3)(o 13)raw label auth level root reg first last past).
 pose(hd:=and_left _ _ _ caller).
 assert(formation:derives G(prices P0(addr 0)E(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by part hd.
 assert(ty0:derives G(ty P0(Succ n)E(o 0)(srt(o 2))))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ formation))];eqs).
 assert(operand:derives G(ty P0(Succ n)E x(o 0)))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ hd))))];eqs).
 pose(ck:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(original:=and_intro _ _ _ ty0(ArithmeticTypingRowDescent.from_typing G P0(Succ n)E(o 0)(srt(o 2))ck ty0)).
 exact(ArithmeticDevelopedRegisteredLeafClock.at_clock G X Z P w Q U0 D V C oh th addr p n x(o 0)(o 12)u m(o 3)(o 13)raw label q y c Aout Bout
  K F ST SR budget v r(ord P0)k D0 u0(o 2)z script L H Y a i b j auth level reg first last past nonapp tables op fired syntax ready root link res paid(ArithmeticOrderDeductions.reflexive _ _)place original
  (ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res operand)actual my after machine pass).
Qed.
Theorem at_beta G X Z P w Q U0 D V C oh th (addr:fs) p q fn x C0 o u m
 R Pol d old s r F Copy lab flag Aout Bout K0 D0 z A B returned U ca ai cb bi rx0 h1 y1 h2
 K S ST SR budget v ctrl k arg raw script L H Y ca0 i cb0 j (N:=obs X)(M:=dst S ST SR)(E:=addr 1)
 (auth:derives G(grant X Z P w Q U0 D V C oh th))(level:derives G(Eq(s 1)(w 3)))(root:derives G(Eq(w 0)(Succ(w 3))))
 (caller:derives G(origin X(addr 0)E fn x C0 o))(registered:derives G(register X Z P w(addr 0)E(addr 2)(addr 3)(addr 4)(addr 5)x(o 12)u m(o 0)(o 3)(o 13)))
 (first:bd G p(addr 4)u m)(last:bd G p(s 1)(s 3)(s 5))(past:derives G(path p(key(addr 4)u m)(key(s 1)(s 3)(s 5))))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(link:derives G(ArithmeticDevelopedDeclarationLink.declared N(w 3)(w 4)(w 1)V))
 (res:sup G N K M S ST SR budget v ctrl)(paid:derives G(stamp N K M S v ctrl(ord N)))
 (place:derives G(scene N S v ctrl(s 1)k E D0 arg))(actual:derives G(row K(s 1)k arg(o 0)raw script A))
 (product:derives G(Eq U(pi L H)))(my:derives G(ArithmeticTypedSourceTransfer.models Y))(after:derives G(prices Y(s 1)D0 L H ca0 i cb0 j))
 (site:ArithmeticUniformSweepSite.site G(clocks R Pol)p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (kids:derives G(ArithmeticUniformSweepProvenance.call(clocks R Pol)p d old s r))(fr:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (check:derives G(cfg K0))(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy lab flag))
 (body:derives G(Not(shape true(r 3))))(fired:derives G(Eq(r 9)(lam Aout Bout)))
 (lower:derives G(ArithmeticCapturedLowerEntry.row K0(ArithmeticCapturedLiteralEntry.slots(s 1)D0 z A B returned U ca ai cb bi)(r 3)rx0 h1 y1 h2))
 (ty0:derives G(ty K0(s 1)D0 returned U)):
 derives G(Or(shape false x)(rd(pars p)(s 1)(r 9)lab i j)).
Proof.
 pose(store:=ArithmeticLiftedPassInvariant.graphs G(core R Pol)p q(ArithmeticUniformSweepSite.enabled site)).
 pose(both:=ArithmeticLiftedPassEdges.children G(core R Pol)p d(ArithmeticRankedRedexProgram.Application old)s _ _ _ _ _ _ kids).
 pose(guards:=ArithmeticFusedOccurrenceCopySweep.inputs G _ p d old s r kids).
 pose(syntax:=ArithmeticDevelopedRegisteredBeta.raw_table G p q store(and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 site)))).
 pose(id0:=ArithmeticDevelopedSelectedOperandIdentity.at_firing G p s r d old F Copy lab flag Aout Bout K0(s 1)D0 z A B returned U ca ai cb bi rx0 h1 y1 h2 check fr cp body fired lower ty0).
 pose(raw_id:=and_left _ _ _ id0);pose(mark_id:=and_left _ _ _ (and_right _ _ _ id0)).
 pose(cost:=transitivity _ _ _ _ (symmetry _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ id0))))product).
 assert(run:derives G(row K(s 1)k arg(o 0)raw script(pi L H)))by(apply and_intro;[exact(and_left _ _ _ actual)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ actual)];eqs]).
 pose(lm:=transitivity _ _ _ _ (symmetry _ _ _ raw_id)fired).
 eapply or_elim;[apply classical|apply or_left,here|apply or_right].
 pose(skip:=Not(shape false x));pose(J:=skip::G).
 assert(res1:sup J N K M S ST SR budget v ctrl)by(destruct res;constructor;apply under;assumption).
 assert(b0:bd J p(addr 4)u m)by(destruct first as [[hn ht] hl];repeat split;apply under;assumption).
 assert(b1:bd J p(s 1)(s 3)(s 5))by(destruct last as [[hn ht] hl];repeat split;apply under;assumption).
 pose(answer:=at_argument J X Z P w Q U0 D V C oh th addr p(s 1)fn x C0 o u m(s 3)(s 5)(ArithmeticLiftedPassStorage.fields p)(r 6)(r 7)Aout Bout
  K S ST SR budget v ctrl k D0 arg raw script L H Y ca0 i cb0 j(under _ _ _ auth)(under _ _ _ level)(under _ _ _ root)(under _ _ _ caller)(under _ _ _ registered)b0 b1(under _ _ _ past)(here G skip)
  (under _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store))))(under _ _ _ (and_right _ _ _ both))(under _ _ _ lm)(under _ _ _ syntax)
  (under _ _ _ ready)(under _ _ _ link)res1(under _ _ _ paid)(under _ _ _ place)(under _ _ _ run)(under _ _ _ my)(under _ _ _ after)
  (under _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr))(under _ _ _ (and_right _ _ _ guards))).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.point J(pars p)(s 1)(r 6)(r 7)(r 9)lab i j(under _ _ _ raw_id)(under _ _ _ mark_id)answer).
Qed.
End ArithmeticDevelopedRegisteredCallerLeaf.
Print Assumptions ArithmeticDevelopedRegisteredCallerLeaf.at_argument.
Print Assumptions ArithmeticDevelopedRegisteredCallerLeaf.at_beta.
