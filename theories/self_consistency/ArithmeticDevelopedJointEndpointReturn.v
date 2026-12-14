(** Pay both origins of a lambda returned by a physical beta, using its signed callee and the recursive argument result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticRankedLookupInterfaces ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkView ArithmeticFusedRetainedCalleeFormation ArithmeticDevelopedRegisteredOperator
 ArithmeticDevelopedPhysicalCallerGrades ArithmeticDevelopedReturnedProductGrades ArithmeticDevelopedReturnedBinderGrades ArithmeticDevelopedReturnedBinderOrigin
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepSite ArithmeticRankedRedexProgram
 ArithmeticSelectedStampWitness ArithmeticRankedRedexCases ArithmeticSelectedLambdaComparison ArithmeticFusedOccurrenceCopyInterface ArithmeticBinaryConstructors
 ArithmeticRankStampWitness ArithmeticUniformRankedNodes ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticFusedReturnGradeInduction ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedCompactVariableOrigin
 ArithmeticTypingFunctionality ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSelectedTypedMarkTable ArithmeticDevelopedSelectedBody ArithmeticParallelPassBounds ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedReturnedBinderProduct ArithmeticDevelopedEndpointPriceBeta ArithmeticDevelopedEndpointPriceQuery
 ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopyRootedDeadline ArithmeticLiftedPassEdges ArithmeticFusedOccurrenceCopyDeadline
 ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyHead ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticOriginalApplicationOccurrences ArithmeticCapturedBinderRows ArithmeticFusedPathDeclarationNestedLambda ArithmeticTreeCodes ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticUniformSweepBeta ArithmeticPairDeductions ArithmeticOrderDeductions ArithmeticStampCopySupply ArithmeticOffsetSubstitutionSetup.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedSignedLowerCallee.
Module ArithmeticDevelopedJointEndpointReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation op:=ArithmeticDevelopedRegisteredOperator.operator.
Local Abbreviation formed:=ArithmeticFusedRetainedCalleeFormation.certified. Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation call_rule:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row. Local Abbreviation past:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation cal:=ArithmeticDevelopedReturnedBinderGrades.calibrated.
Local Abbreviation request:=ArithmeticDevelopedEndpointPriceQuery.query. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Lemma strict_at_read G p old s r d F chart level i j
 (fr:frame G p old s d r F)(read:derives G(read0 chart level(lam(r 2)(r 3))(r 4)i j)):derives G(Le(Succ i)(s 6)).
Proof.
 pose(ret:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr);pose(label:=and_left _ _ _ ret).
 assert(cut:derives G(Le(Succ(r 14))(s 6)))by field ret.
 assert(price:derives G(Eq i(r 14))).
 { eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true chart(lam(r 2)(r 3))(r 4)level i j);[exact read|].
   intros J f w more fit fields;pose proof(more _ label)as eq0;cbn[rename_formula]in eq0;unfold ArithmeticRankedRedexProgram.binder_stamp in eq0;rewrite !ArithmeticCallSyntax.pair_rename in eq0.
   pose(eq1:=and_left _ _ _ (and_right _ _ _ fields)).
   pose(same:=transitivity _ _ _ _ (symmetry _ _ _ eq1)eq0).
   exact(ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ same)). }
 exact(ArithmeticOrderDeductions.left_equality _ _ _ _ (successor _ _ _ (symmetry _ _ _ price))cut).
Qed.
Lemma cal_later G p n t l i j J f(m:mv G J f)(paid:cal G p n t l i j):cal J(rr f p)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j).
Proof.
 intros K h a b ext ask.
 repeat rewrite rename_term_comp in ask|-*.
 pose(g:=fun k=>h(f k));assert(eq:forall k,rr h(rr f p)k=rr g p k)by(intro k;exact(rename_term_comp(p k)h f)).
 rewrite(ArithmeticFusedOccurrenceCopyInterface.reading_ext (pars(rr h(rr f p)))(pars(rr g p)) _ _ _ _ _ ltac:(intros [|[|[|k]]];unfold pars,ArithmeticUniformStampObservers.rank_size;repeat rewrite eq;reflexivity))in ask.
 rewrite ?(rename_term_comp l h f) in ask.
 rewrite ?(rename_term_comp i h f),?(rename_term_comp j h f).
 exact(paid K g a b(ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ m ext)ask).
Qed.
Lemma body_case G p s r d old F copy label flag Aout Bout i j
 (fr:frame G p old s d r F)(aligned:derives G(align s r))(cp:derives G(cert(worker p s r d)copy label flag))(end0:derives G(post p s r d label flag))
 (result:derives G(Eq(r 9)(lam Aout Bout)))(body:cal G p(Succ(s 1))(r 3)(r 11)i j):
 derives G(Imp(shape true(r 3))(read0(pars p)(s 1)(r 9)label i j)).
Proof.
 apply imp_intro;eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2(r 3));[|apply here];unfold ArithmeticQuantifierBlocks.raise.
 rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren;pose(f:=fun k=>2+k).
 match goal with |-derives (?H::?K) _=>pose(J:=H::K);assert(m:mv G J f)by(intros B hb;apply(ArithmeticSourceModelWitnesses.under_block 2(shape true(r 3)::G)(r 3)H),under;exact hb)end.
 eapply(ArithmeticDevelopedReturnedBinderGrades.from_binder J(rr f p)(rr f s)(rr f r)(rn f d)old(ArithmeticOffsetSubstitutionSetup.rename_parameters f F)(rn f copy)(rn f label)(rn f flag)(Var 1)(Var 0)(rn f Aout)(rn f Bout)(rn f i)(rn f j)).
 - exact(ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ m fr).
 - exact(m _ aligned).
 - pose proof(m _ cp)as a;rewrite ArithmeticFusedOccurrenceCopyRootedDeadline.certified_ren,(ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren _ _ _ _ _))in a;exact a.
 - lift m end0 ArithmeticUniformSweepBeta.post_ren.
 - apply here.
 - pose proof(m _ result)as a;cbn[rename_formula]in a;rewrite ArithmeticBinaryConstructors.binary_rename in a;exact a.
 - exact(cal_later _ _ _ _ _ _ _ _ _ m body).
Qed.
Theorem at_signed G X Z R P p old s r d F D U C ca i cb j K M N Y v z returned T xr h yr script
 L H ca0 av0 cb0 bv0 Aout Bout copy label flag X0 E fn x C0 o K1 k arg raw h0
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K v))(cash:derives G(funds v M))
 (kids:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))
 (fr:frame G p old s d r F)(signed:derives G(op X Z(s 1)D(lam(r 2)(r 3))U(r 4)))
 (model0:derives G(rank(src X)))
 (entry:derives G(lower K(slots(s 1)D z(r 2)C returned T ca i cb j)(r 3)xr h yr script))
 (output:derives G(Eq T(pi L H)))(after:derives G(grades Y(s 1)D L H ca0 av0 cb0 bv0))
 (ih:derives G(past M N(s 6)))(aligned:derives G(align s r))(cp:derives G(cert(worker p s r d)copy label flag))(end0:derives G(post p s r d label flag))
 (result:derives G(Eq(r 9)(lam Aout Bout)))
 (caller:derives G(ArithmeticOriginalApplicationOccurrences.origin X0(Succ(s 1))E fn x C0 o))(run:derives G(ArithmeticCapturedBinderRows.row K1(s 1)k arg(o 0)raw h0(r 2)))
 (operand:derives G(request(obs X0)K1 Y E D p(s 1)k arg(o 0)(s 3)(s 5)(pair(r 6)(r 7)))):
 derives G(read0(pars p)(s 1)(r 9)label av0 bv0).
Proof.
 pose(basis:=ArithmeticDevelopedSignedLowerCallee.at_frame G X Z K p old s r d F D U C z returned T ca i cb j xr h yr script mx mk fr signed entry).
 pose(bank:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(calibrated:=ArithmeticDevelopedReturnedBinderProduct.at_body G K M N Y X Z p(Succ(s 1))v(slots(s 1)D z(r 2)C returned T ca i cb j)(r 3)xr h yr script(r 11)L H ca0 av0 cb0 bv0(s 6)
  mk mm mx my km mn fit cash entry output after ih (and_right _ _ _ basis)(and_left _ _ _ signed)model0 bank(and_left _ _ _ basis)).
 pose(retain:=body_case G p s r d old F copy label flag Aout Bout av0 bv0 fr aligned cp end0 result calibrated).
 eapply or_elim;[exact(classical G(shape true(r 3)))|eapply imp_elim;[apply under;exact retain|apply here]|].
 match goal with |-derives (?H::?J) _=>pose(next:=H::J);pose(neg:=here J H)end.
 eapply(ArithmeticDevelopedEndpointPriceBeta.at_selected next X0 E p d old s r R P fn x C0 o F copy label flag Aout Bout K D z(r 2)C returned T ca i cb j xr h yr script K1 k D arg raw h0 L H Y ca0 av0 cb0 bv0).
 all:try(apply under;assumption).
 - exact(ArithmeticFusedOccurrenceCopyDeadline.under_frame _ _ _ _ _ _ _ _ fr).
 - exact neg.
Qed.
Theorem at_firing G X Z R P p old s r d F D C ca i cb j K M N Y v z returned T xr h yr script
 L H ca0 av0 cb0 bv0 Aout Bout copy label flag X0 E fn x C0 o K1 k arg raw h0
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K v))(cash:derives G(funds v M))
 (kids:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))
 (fr:frame G p old s d r F)(signed:derives G(op X Z(s 1)D(lam(r 2)(r 3))(pi(r 2)C)(r 4)))
 (formation:derives G(formed(obs X)(s 1)D(r 2)(r 3)C ca i cb j))(model0:derives G(rank(src X)))
 (entry:derives G(lower K(slots(s 1)D z(r 2)C returned T ca i cb j)(r 3)xr h yr script))
 (output:derives G(Eq T(pi L H)))(after:derives G(grades Y(s 1)D L H ca0 av0 cb0 bv0))
 (ih:derives G(past M N(s 6)))(aligned:derives G(align s r))(cp:derives G(cert(worker p s r d)copy label flag))(end0:derives G(post p s r d label flag))
 (result:derives G(Eq(r 9)(lam Aout Bout)))
 (caller:derives G(ArithmeticOriginalApplicationOccurrences.origin X0(Succ(s 1))E fn x C0 o))(run:derives G(ArithmeticCapturedBinderRows.row K1(s 1)k arg(o 0)raw h0(r 2)))
 (operand:derives G(request(obs X0)K1 Y E D p(s 1)k arg(o 0)(s 3)(s 5)(pair(r 6)(r 7)))):
 derives G(read0(pars p)(s 1)(r 9)label av0 bv0).
Proof.
 eapply(at_signed G X Z R P p old s r d F D(pi(r 2)C)C ca i cb j K M N Y v z returned T xr h yr script L H ca0 av0 cb0 bv0 Aout Bout copy label flag X0 E fn x C0 o K1 k arg raw h0);assumption.
Qed.
End ArithmeticDevelopedJointEndpointReturn.
Print Assumptions ArithmeticDevelopedJointEndpointReturn.at_firing.
Print Assumptions ArithmeticDevelopedJointEndpointReturn.at_signed.
