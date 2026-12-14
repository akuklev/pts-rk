(** A component's original counted path and normal endpoint suffice to
    read the actual component at the other end of a classifier prefix. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticDomainSyntax ArithmeticCheckerFacts ArithmeticModelCarrier
 ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram ArithmeticStandardProgram
 ArithmeticStandardChainSyntax ArithmeticStandardOffsetSyntax ArithmeticSelectedStampPrefixSupply ArithmeticFusedZeroSelection ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftProgram ArithmeticFusedSymbolicVectorCode
 ArithmeticFusedPathAnnotation ArithmeticScopeCarrier ArithmeticRawNormalRecoverySyntax ArithmeticWorkerBodyRankOneResult ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticDevelopedClassifierNormalPath ArithmeticDevelopedClassifierOffsets ArithmeticDevelopedClassifierTravel ArithmeticDevelopedComponentNormal
 ArithmeticDevelopedPrefixBudget ArithmeticDevelopedInsertionModels ArithmeticDevelopedComponentReadStep ArithmeticDevelopedComponentReadTravel
 ArithmeticDevelopedComponentReadback ArithmeticSourceStageSelection.
Module ArithmeticDevelopedComponentReadSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation dep:=ArithmeticDevelopedClassifierNormalPath.depth. Local Abbreviation slot:=ArithmeticDevelopedClassifierNormalPath.slot.
Local Abbreviation code:=(ArithmeticFusedSymbolicVectorCode.code 6). Local Abbreviation cert:=ArithmeticDevelopedClassifierTravel.certificate.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation reserve:=ArithmeticDevelopedPrefixBudget.reserve.
Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound. Local Abbreviation aux:=ArithmeticTypingOffsetParameters.src_aux.
Local Abbreviation raw:=ArithmeticTypingOffsetParameters.src_original. Local Abbreviation amt:=ArithmeticTypingOffsetParameters.amount.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain. Local Abbreviation std:=ArithmeticStandardProgram.fact.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation end_read:=ArithmeticDevelopedComponentReadback.result.
Definition overhead w:=ArithmeticRawNormalRecoverySyntax.limit(ArithmeticScopeCarrier.scope_limit(Add w(ArithmeticWorkerBodyRankOneResult.code w))).
Lemma overhead_ren w f:rn f(overhead w)=overhead(rn f w).
Proof. unfold overhead;rewrite ArithmeticRawNormalRecoverySyntax.limit_rename,ArithmeticScopeCarrier.scope_limit_rename;cbn[rename_term];rewrite ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Theorem at_tables G c U V Y Z start stop A B C D R N H T j z target
 (syntax:derives G(ArithmeticCheckerFacts.model U Y(Succ U)))(norms:derives G(ArithmeticNormalizedFacts.model V Y(Succ U)Z(Succ V)))
 (cert0:cert G(code start)(code stop))(models:derives G(chain A B C D R N H T))
 (path:derives G(std D T(dep c(start 0))(start(slot c))j z))(nf:derives G(ArithmeticNormalizedFacts.fact Z(Succ V) ArithmeticNormalizedProgram.Normal[dep c(start 0);z]))
 (go:end_read G(dep c(stop 0))(stop(slot c))j target):derives G target.
Proof.
 destruct cert0 as [W X O mr mo history].
 pose(resources:=[Succ W;dep c(start 0);z;dep c(stop 0);stop(slot c);U;V;A;B;C;D]).
 pose(w:=sum resources).
 eapply(ArithmeticSelectedStampPrefixSupply.offset G(Add(reserve w j)(overhead w))W target);intros J f q a width amount m.
 pose(ww:=rn f w);pose(jj:=rn f j);pose(S:=rr f start);pose(E:=rr f stop).
 assert(money:derives J(Le(reserve ww jj)(low q))).
 { unfold ww,jj;rewrite width,<-ArithmeticDevelopedPrefixBudget.reserve_ren;apply(a(Le(reserve w j)(Add(reserve w j)(overhead w))));apply ArithmeticAdditionCancellation.extend_right. }
 assert(extra:derives J(ArithmeticDevelopedComponentReadStep.extra q ww)).
 { change(derives J(Le(overhead ww)(low q)));unfold ww;rewrite width,<-overhead_ren;apply(a(Le(overhead w)(Add(reserve w j)(overhead w))));apply ArithmeticDigitBounds.extend_left. }
 assert(wide:derives J(Le ww(low q))).
 { eapply(transitive J ww(rn f(reserve w j))(low q));[apply(a(Le w(reserve w j)));apply ArithmeticFusedZeroSelection.component,ArithmeticFusedZeroSelection.first|
   rewrite ArithmeticDevelopedPrefixBudget.reserve_ren;exact money]. }
 assert(paid:forall t,ArithmeticFusedZeroSelection.position t resources->derives J(Le(rn f t)ww)).
 { intros t pos;exact(a _ (ArithmeticFusedZeroSelection.component G resources t pos)). }
 assert(budget:derives J(ArithmeticDevelopedComponentReadTravel.budget q(rn f W)ww)).
 { pose(limit:=paid(Succ W)(ArithmeticFusedZeroSelection.first _ _)).
   apply and_intro;[eapply transitive;[eapply transitive;[eapply successor_right;apply reflexive|exact limit]|eapply transitive;[exact wide|eapply transitive;[exact(ArithmeticTypingOffsetModels.source_input_bound _ _ m)|
   exact(ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m))]]]|apply and_intro;[rewrite amount;apply reflexive|exact limit]]. }

 assert(bound:forall t,ArithmeticFusedZeroSelection.position t resources->derives J(Le(rn f t)(low q)))by(intros t p;exact(transitive _ _ _ _ (paid t p)wide)).
 assert(seed:derives J(ArithmeticDevelopedComponentReadback.initial q ww(dep c(S 0))(S(slot c))jj(rn f z))).
 { assert(rs:derives J(Le(rn f U)(low q)))by(apply(bound U);repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]).
   assert(ns:derives J(Le(rn f V)(low q)))by(apply(bound V);repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]).
   apply and_intro;[|apply and_intro;[|apply and_intro]].
   - eapply(ArithmeticRelativeModelCarrier.normalized_fact J(rn f V)(low q)(rn f Y)(Succ(rn f U))(raw q)(Succ(low q))(rn f Z)(aux q)
     ArithmeticNormalizedProgram.Normal[dep c(S 0);rn f z]ns(ArithmeticSuccessorDeductions.successor_monotone _ _ _ rs));[exact(ArithmeticModelCarrier.original_included _ _ _ _ _ rs ltac:(lift a syntax ArithmeticCheckerFacts.model_rename)(ArithmeticTypingOffsetSetup.source_original _ _ m))|
     lift a norms ArithmeticNormalizedFacts.model_rename|exact(ArithmeticTypingOffsetSetup.source_auxiliary _ _ m)|].
     pose proof(a _ nf)as nn;rewrite ArithmeticNormalizedFacts.fact_rename in nn;cbn[map]in nn;rewrite ArithmeticDevelopedComponentNormal.depth_ren in nn;exact nn.
   - eapply(ArithmeticDevelopedInsertionModels.include_path J q(rn f A)(rn f B)(rn f C)(rn f D)(rn f R)(rn f N)(rn f H)(rn f T));[exact m|lift a models ArithmeticStandardChainSyntax.chain_rename|
     apply(bound A)|apply(bound B)|apply(bound C)|apply(bound D)|pose proof(a _ path)as run;rewrite ArithmeticStandardProgram.fact_rename,ArithmeticDevelopedComponentNormal.depth_ren in run;exact run];
     repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
   - unfold S,rr;rewrite <-ArithmeticDevelopedComponentNormal.depth_ren;apply(paid(dep c(start 0)));repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
   - apply(paid z);repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]. }
 eapply(ArithmeticDevelopedComponentReadback.located J c(rn f W)(rn f X)(rn f O)q ww jj S E(rn f z)_);[lift a mr ArithmeticCheckerFacts.model_rename|
 lift a mo ArithmeticOffsetShiftProgram.model_rename| |exact m|exact money|exact extra|exact budget|exact seed| | |].
 - pose proof(a _ history)as route;rewrite ArithmeticDevelopedClassifierOffsets.path_ren,!ArithmeticFusedSymbolicVectorCode.code_ren in route;exact route.
 - unfold E,rr;rewrite <-ArithmeticDevelopedComponentNormal.depth_ren;apply(paid(dep c(stop 0)));repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
 - apply(paid(stop(slot c)));repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
 - intros K g Q y b machine obs;rewrite ArithmeticDomainSyntax.rename_formula_comp;unfold E,rr,jj in obs;rewrite <-ArithmeticDevelopedComponentNormal.depth_ren,!rename_term_comp in obs.
   exact(go K _ Q y(ArithmeticSourceStageSelection.compose _ _ _ _ _ a b)machine obs).
Qed.
Theorem at_read G c P start stop A B C D R N H T j z target
 (mp:derives G(conditions P))(cert0:cert G(code start)(code stop))(models:derives G(chain A B C D R N H T))
 (path:derives G(std D T(dep c(start 0))(start(slot c))j z))(nf:derives G(norm P(dep c(start 0))z))
 (go:end_read G(dep c(stop 0))(stop(slot c))j target):derives G target.
Proof. exact(at_tables G c(syntax_bound P)(normal_bound P)(syntax_table P)(normal_table P)start stop A B C D R N H T j z target
 (original_model _ _ mp)(normal_model _ _ mp)cert0 models path nf go). Qed.
End ArithmeticDevelopedComponentReadSupply.
Print Assumptions ArithmeticDevelopedComponentReadSupply.at_read.
