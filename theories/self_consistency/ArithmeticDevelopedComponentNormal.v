(** Purchase the two scratch observers from the actual history and
    recover component normality in the designated checker. The latter
    only pays for its own endpoint scope query. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticDevelopedClassifierTravel ArithmeticDevelopedClassifierNormalPath ArithmeticDevelopedClassifierOffsets ArithmeticFusedSymbolicVectorCode
 ArithmeticScopePolynomialRecovery ArithmeticRawNormalRecoverySyntax ArithmeticRawNormalRecovery ArithmeticSelectedStampPrefixSupply ArithmeticFusedZeroSelection
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftProgram
 ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticCallSyntax ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedComponentNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation slot:=ArithmeticDevelopedClassifierNormalPath.slot. Local Abbreviation depth:=ArithmeticDevelopedClassifierNormalPath.depth.
Local Abbreviation at0:=ArithmeticDevelopedClassifierNormalPath.at_point. Local Abbreviation cost:=ArithmeticDevelopedClassifierNormalPath.cost.
Local Abbreviation code:=(ArithmeticFusedSymbolicVectorCode.code 6). Local Abbreviation certificate:=ArithmeticDevelopedClassifierTravel.certificate.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation aux:=ArithmeticTypingOffsetParameters.src_aux. Local Abbreviation raw:=ArithmeticTypingOffsetParameters.src_original.
Local Abbreviation sc:=ArithmeticScopePolynomialRecovery.capacity. Local Abbreviation nf:=ArithmeticRawNormalRecoverySyntax.limit.
Definition query c (s:nat->term):=invoke Scope[depth c(s 0);s(slot c)].
Definition price c M s:=And(Le(sc(query c s))(syntax_bound M))(Le(nf(query c s))(normal_bound M)).
Lemma depth_ren c n f:rn f(depth c n)=depth c(rn f n).
Proof. destruct c;reflexivity. Qed.
Lemma query_ren c s f:rn f(query c s)=query c(rr f s).
Proof. unfold query;rewrite ArithmeticCallSyntax.invoke_rename;cbn[map];rewrite depth_ren;reflexivity. Qed.
Lemma at_ren c T W s f:rename_formula f(at0 c T W s)=at0 c(rn f T)(rn f W)(rr f s).
Proof. unfold at0,ArithmeticDevelopedClassifierNormalPath.normal;rewrite fact_rename;cbn[map];rewrite depth_ren;reflexivity. Qed.
Lemma price_ren c M s f:rename_formula f(price c M s)=price c(rename_parameters f M)(rr f s).
Proof. unfold price;cbn[rename_formula];rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticRawNormalRecoverySyntax.limit_rename,query_ren;reflexivity. Qed.
Theorem in_checker G c P M start stop (mp:derives G(conditions P))(mm:derives G(conditions M))
 (route:certificate G(code start)(code stop))(initial:derives G(at0 c(normal_table P)(normal_bound P)start))(space:derives G(price c M stop)):
 derives G(at0 c(normal_table M)(normal_bound M)stop).
Proof.
 destruct route as [W R O mr mo history].
 pose(resources:=[W;syntax_bound P;normal_bound P;sc(cost W);nf(cost W)]).
 eapply(ArithmeticSelectedStampPrefixSupply.offset G(sum resources)W);intros J f q more width amount machine.
 pose(src:=rename_parameters f P);pose(dst:=rename_parameters f M).
 assert(paid:forall t,ArithmeticFusedZeroSelection.position t resources->derives J(Le(rn f t)(low q))).
 { intros t where0;rewrite width;exact(more _ (ArithmeticFusedZeroSelection.component G resources t where0)). }
 assert(source:derives J(conditions src))by(lift more mp conditions_rename).
 assert(target:derives J(conditions dst))by(lift more mm conditions_rename).
 assert(sfit:derives J(Le(syntax_bound src)(low q)))by(apply(paid(syntax_bound P));repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]).
 assert(nfit:derives J(Le(normal_bound src)(low q)))by(apply(paid(normal_bound P));repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]).
 assert(ready:derives J(ArithmeticDevelopedClassifierNormalPath.room q(rn f W))).
 { apply and_intro;[eapply transitive;[apply(paid W);apply ArithmeticFusedZeroSelection.first|eapply transitive;[exact(ArithmeticTypingOffsetModels.source_input_bound _ _ machine)|exact(ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ machine))]]|].
   apply and_intro;[rewrite amount;apply reflexive|apply and_intro];
   [rewrite <-ArithmeticDevelopedClassifierNormalPath.cost_ren,<-ArithmeticScopePolynomialRecovery.capacity_rename;apply(paid(sc(cost W)))|
    rewrite <-ArithmeticDevelopedClassifierNormalPath.cost_ren,<-ArithmeticRawNormalRecoverySyntax.limit_rename;apply(paid(nf(cost W)))];
   repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]. }
 pose proof(more _ initial)as before;rewrite at_ren in before.
 assert(begin0:derives J(at0 c(aux q)(low q)(rr f start))).
 { eapply(ArithmeticRelativeModelCarrier.normalized_fact J(normal_bound src)(low q)(syntax_table src)(Succ(syntax_bound src))(raw q)(Succ(low q))(normal_table src)(aux q)
   ArithmeticNormalizedProgram.Normal[depth c(rr f start 0);rr f start(slot c)] nfit(ArithmeticSuccessorDeductions.successor_monotone _ _ _ sfit));
   [exact(ArithmeticModelCarrier.original_included _ _ _ _ _ sfit(original_model _ _ source)(ArithmeticTypingOffsetSetup.source_original _ _ machine))|
    exact(normal_model _ _ source)|exact(ArithmeticTypingOffsetSetup.source_auxiliary _ _ machine)|exact before]. }
 pose proof(more _ history)as route;rewrite ArithmeticDevelopedClassifierOffsets.path_ren,!ArithmeticFusedSymbolicVectorCode.code_ren in route.
 pose(last:=ArithmeticDevelopedClassifierNormalPath.along J c(rn f W)(rn f R)(rn f O)q(rr f start)(rr f stop)
 ltac:(lift more mr model_rename)ltac:(lift more mo ArithmeticOffsetShiftProgram.model_rename)machine ready route begin0).
 pose(n:=depth c(rr f stop 0));pose(t:=rr f stop(slot c));pose(D:=query c(rr f stop)).
 pose(scoped:=ArithmeticTypingOffsetCarrier.normal_subject J q n t machine last).
 pose proof(more _ space)as funds;rewrite price_ren in funds;rewrite at_ren.
 pose(end_scope:=ArithmeticScopePolynomialRecovery.recover J _ _ _ _ D n t(ArithmeticTypingOffsetModels.scope_original _ _ machine)(original_model _ dst target)
 (and_left _ _ _ funds)scoped(reflexive J D)).
 exact(ArithmeticRawNormalRecovery.recover J true _ _ _ _ _ _ _ _ D n t(ArithmeticTypingOffsetSetup.source_auxiliary _ _ machine)
 (original_model _ dst target)(normal_model _ dst target)(and_right _ _ _ funds)last end_scope(reflexive J D)).
Qed.
End ArithmeticDevelopedComponentNormal.
Print Assumptions ArithmeticDevelopedComponentNormal.in_checker.
