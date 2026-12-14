(** Use the two actual substitution reads at the first selected operator.
    The strict price and the lower row are reconstructed at this firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticFusedSelectedTypedMarkTable ArithmeticSelectedStampWitness
 ArithmeticDevelopedSignedLowerCallee ArithmeticDevelopedPhysicalOperandPredecessor ArithmeticFusedExposedCalleeRow ArithmeticFusedCalleeProductRead
 ArithmeticDevelopedLowerSortReturn ArithmeticDevelopedJointEndpointReturn ArithmeticDevelopedRegisteredLeafCallee ArithmeticOriginalApplicationOccurrences
 ArithmeticDevelopedRegisteredOperator ArithmeticFusedRetainedCalleeFormation ArithmeticUniformSweepSite ArithmeticFusedOccurrenceCopyPolicy ArithmeticRankedRedexProgram
 ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticRankedRedexCases ArithmeticSelectedLambdaComparison
 ArithmeticRankedLookupInterfaces ArithmeticUniformContractumSupply ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedReturnGradeInduction
 ArithmeticCapturedBinderRows ArithmeticFusedCompactVariableOrigin ArithmeticWorkerBodyLabelledLambda ArithmeticDevelopedEndpointPriceQuery
 ArithmeticTreeCodes ArithmeticUniformRankedNodes ArithmeticFusedOccurrenceCopyInterface ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix
 ArithmeticDevelopedSourcePolicy ArithmeticFusedSelectedIndexedQuery ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedRegisteredOperandCopy.
Module ArithmeticDevelopedFundedLeafReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation op:=ArithmeticDevelopedRegisteredOperator.operator. Local Abbreviation formed:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation past:=ArithmeticFusedReturnGradeInduction.prior. Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation request:=ArithmeticDevelopedEndpointPriceQuery.query.
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation register:=ArithmeticFusedSelectedIndexedQuery.contents. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Theorem from_reads G X Z R P p old s r d F D U C ca i cb j K M N Y v z returned T xr h yr script
 L H ca0 av0 cb0 bv0 Aout Bout copy label flag X0 E fn x C0 o K1 k arg raw h0 B bound c0 cost
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K v))(cash:derives G(funds v M))
 (kids:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))
 (fr:frame G p old s d r F)(signed:derives G(op X Z(s 1)D(lam(r 2)(r 3))U(r 4)))
 (model0:derives G(rank(src X)))
 (bk:derives G(inc B K))(space:derives G(ArithmeticFusedExposedCalleeRow.space bound K))
 (limits:ArithmeticFusedCalleeProductRead.bounds G bound[s 1;D;z;r 2;j])(rank_bound:derives G(Le(normal_bound B)bound))
 (declaration:derives G(formed K(s 1)D(r 2)(r 3)C ca i cb j))(argument:derives G(typed K(s 1)D z(r 2)))
 (classifier:derives G(sorted K(s 1)D T c0 cost))(sorts:ArithmeticDevelopedLowerSortReturn.witness G K(s 6))
 (body_read:derives G(row B(s 1)Zero z(r 3)xr h returned))(type_read:derives G(row B(s 1)Zero z C yr script T))
 (output:derives G(Eq T(pi L H)))(after:derives G(grades Y(s 1)D L H ca0 av0 cb0 bv0))
 (ih:derives G(past M N(s 6)))(aligned:derives G(align s r))(cp:derives G(cert(worker p s r d)copy label flag))(end0:derives G(post p s r d label flag))
 (result:derives G(Eq(r 9)(lam Aout Bout)))
 (caller:derives G(ArithmeticOriginalApplicationOccurrences.origin X0(Succ(s 1))E fn x C0 o))(run:derives G(ArithmeticCapturedBinderRows.row K1(s 1)k arg(o 0)raw h0(r 2)))
 (operand:derives G(request(obs X0)K1 Y E D p(s 1)k arg(o 0)(s 3)(s 5)(pair(r 6)(r 7)))):
 derives G(read0(pars p)(s 1)(r 9)label av0 bv0).
Proof.
 pose(body:=and_right _ _ _ declaration).
 pose(basis:=ArithmeticDevelopedSignedLowerCallee.from_typing G X Z K p old s r d F D U C ca i mx mk fr signed
  (and_left _ _ _ (and_left _ _ _ body))(and_left _ _ _ (and_right _ _ _ body))).
 pose(entry:=ArithmeticDevelopedPhysicalOperandPredecessor.lower_from_reads G B K bound(s 6)(s 1)D(r 2)(r 3)C z ca i cb j xr h returned yr script T c0 cost
  mk bk space limits rank_bound declaration argument classifier sorts(and_right _ _ _ basis)body_read type_read).
 eapply(ArithmeticDevelopedJointEndpointReturn.at_signed G X Z R P p old s r d F D U C ca i cb j K M N Y v z returned T xr h yr script L H ca0 av0 cb0 bv0 Aout Bout copy label flag X0 E fn x C0 o K1 k arg raw h0);assumption.
Qed.

Theorem at_firing G X Z R P p old s r d F D U C ca i cb j K M N Y v z returned T xr h yr script
 L H ca0 av0 cb0 bv0 Aout Bout copy label flag E fn x C0 o K1 k arg raw h0 B bound c0 cost P0 w Q U0 C1 oh th q k0 c depth uf u m
 (addr:=fun idx=>nth idx[Succ(s 1);E;k0;c;depth;uf]Zero)
 (auth:derives G(grant X Z P0 w Q U0 D U C1 oh th))(level:derives G(Eq(s 1)(w 3)))
 (registered:derives G(register X Z P0 w(Succ(s 1))E k0 c depth uf fn(o 10)u m(pi(o 0)(o 1))(o 9)(o 11)))
 (start:bd G p depth u m)(stop:bd G p(s 1)(s 2)(s 4))(route:derives G(path p(key depth u m)(key(s 1)(s 2)(s 4))))
 (leaf:derives G(Not(shape false fn)))(site:ArithmeticUniformSweepSite.site G(clocked R P)p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K v))(cash:derives G(funds v M))
 (kids:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))
 (fr:frame G p old s d r F)
 (bk:derives G(inc B K))(space:derives G(ArithmeticFusedExposedCalleeRow.space bound K))
 (limits:ArithmeticFusedCalleeProductRead.bounds G bound[s 1;D;z;r 2;j])(rank_bound:derives G(Le(normal_bound B)bound))
 (declaration:derives G(formed K(s 1)D(r 2)(r 3)C ca i cb j))(argument:derives G(typed K(s 1)D z(r 2)))
 (classifier:derives G(sorted K(s 1)D T c0 cost))(sorts:ArithmeticDevelopedLowerSortReturn.witness G K(s 6))
 (body_read:derives G(row B(s 1)Zero z(r 3)xr h returned))(type_read:derives G(row B(s 1)Zero z C yr script T))
 (output:derives G(Eq T(pi L H)))(after:derives G(grades Y(s 1)D L H ca0 av0 cb0 bv0))
 (ih:derives G(past M N(s 6)))(aligned:derives G(align s r))(cp:derives G(cert(worker p s r d)copy label flag))(end0:derives G(post p s r d label flag))
 (result:derives G(Eq(r 9)(lam Aout Bout)))
 (caller:derives G(ArithmeticOriginalApplicationOccurrences.origin X(Succ(s 1))E fn x C0 o))(run:derives G(ArithmeticCapturedBinderRows.row K1(s 1)k arg(o 0)raw h0(r 2)))
 (operand:derives G(request(obs X)K1 Y E D p(s 1)k arg(o 0)(s 3)(s 5)(pair(r 6)(r 7)))):
 derives G(read0(pars p)(s 1)(r 9)label av0 bv0).
Proof.
 pose(signed:=ArithmeticDevelopedRegisteredLeafCallee.at_firing G X Z P0 w Q U0 D U C1 oh th addr p q fn x C0 o u m R P d old s r auth level caller registered start stop route leaf site kids).
 pose(bank:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 eapply(from_reads G X Z R P p old s r d F D U C ca i cb j K M N Y v z returned T xr h yr script L H ca0 av0 cb0 bv0 Aout Bout copy label flag X E fn x C0 o K1 k arg raw h0 B bound c0 cost);
 first[assumption|field auth|exact(ArithmeticDevelopedRegisteredOperandCopy.price_model bank)].
Qed.
End ArithmeticDevelopedFundedLeafReturn.
Print Assumptions ArithmeticDevelopedFundedLeafReturn.from_reads.
Print Assumptions ArithmeticDevelopedFundedLeafReturn.at_firing.
