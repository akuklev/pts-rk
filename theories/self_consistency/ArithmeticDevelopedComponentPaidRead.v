(** Spend an actual caller ReadN. The counted path, output normality and
    scratch tables used to transport it are all obtained from that row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourcePackets ArithmeticReadbackCommonChain ArithmeticUniformSubstitutionReadback ArithmeticFusedSymbolicReadSubstitution
 ArithmeticFusedSymbolicVectorCode ArithmeticDevelopedClassifierTravel ArithmeticDevelopedClassifierNormalPath ArithmeticDevelopedComponentNormal
 ArithmeticDevelopedComponentReadSupply ArithmeticDevelopedComponentReadback ArithmeticTypingOffsetSetup ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedComponentPaidRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation code:=(ArithmeticFusedSymbolicVectorCode.code 6). Local Abbreviation cert:=ArithmeticDevelopedClassifierTravel.certificate.
Local Abbreviation dep:=ArithmeticDevelopedClassifierNormalPath.depth. Local Abbreviation slot:=ArithmeticDevelopedClassifierNormalPath.slot.
Local Abbreviation obs:=ArithmeticDevelopedComponentReadback.observed. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation common:=ArithmeticStandardChainSyntax.common.
Local Abbreviation row:=ArithmeticReadbackCommonChain.result.
Definition received G n t d target:=forall J f q z j,mv G J f->derives J(cfg q)->derives J(Le j(rn f d))->
 derives J(obs q(rn f n)(rn f t)j z)->derives J(rename_formula f target).
Definition carry G start stop J f (m:mv G J f)(route:cert G(code start)(code stop)):cert J(code(rr f start))(code(rr f stop)).
Proof. rewrite <-!ArithmeticFusedSymbolicVectorCode.code_ren;exact(ArithmeticDevelopedClassifierTravel.moved _ _ _ _ _ m route). Qed.
Theorem at_row G c start stop W R N H T d z target (route:cert G(code start)(code stop))
 (ch:derives G(common W R N H T))(entry:derives G(row W R N T(dep c(start 0))(start(slot c))d z))
 (go:received G(dep c(stop 0))(stop(slot c))d target):derives G target.
Proof.
 eapply ex_elim;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ entry)))|].
 match goal with |-derives (?F::?K) _=>pose(a:=ArithmeticSourceModelWitnesses.under_binder G F);pose(e:=here K F);pose(J:=F::K)end.
 pose proof(a _ ch)as chain;rewrite ArithmeticStandardChainSyntax.common_rename in chain.
 pose proof(a _ entry)as r;rewrite ArithmeticReadbackCommonChain.result_rename,ArithmeticDevelopedComponentNormal.depth_ren in r.
 pose(X:=rr S start);pose(Y:=rr S stop);pose(ww:=rn S W).
 eapply(ArithmeticDevelopedComponentReadSupply.at_tables J c ww ww(rn S R)(rn S N)X Y ww ww ww ww(rn S R)(rn S N)(rn S H)(rn S T)(Var 0)(rn S z)_);
 [exact(ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ chain)|exact(ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ chain)|
 exact(carry G start stop J S a route)|exact chain| |exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r)))|].
 - unfold X,rr;rewrite <-ArithmeticDevelopedComponentNormal.depth_ren;exact(and_right _ _ _ e).
 - intros K f q y b m end0;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   unfold Y,rr in end0;rewrite <-ArithmeticDevelopedComponentNormal.depth_ren,!rename_term_comp in end0.
   eapply(go K _ q y(rn f(Var 0))(join _ _ _ _ _ a b)m);[pose proof(b _ (and_left _ _ _ e))as cost;cbn[rename_formula]in cost;unfold shift_term in cost;rewrite rename_term_comp in cost;exact cost|exact end0].
Qed.
Theorem from_read G c P start stop d z target(m:derives G(conditions P))(route:cert G(code start)(code stop))
 (entry:derives G(read P(dep c(start 0))(start(slot c))d z))(go:received G(dep c(stop 0))(stop(slot c))d target):derives G target.
Proof.
 pose(W:=ArithmeticReadbackCommonChain.limit(syntax_bound P)(normal_bound P)).
 eapply(ArithmeticFusedSymbolicReadSubstitution.fresh G W target);intros J f R N H T a models.
 pose(Q:=rename_parameters f P);pose(X:=rr f start);pose(Y:=rr f stop).
 assert(ok:derives J(conditions Q))by(lift a m conditions_rename).
 pose proof(a _ entry)as rd;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticDevelopedComponentNormal.depth_ren in rd.
 pose(input:=and_intro _ _ _ (original_model _ _ ok)(and_intro _ _ _ (normal_model _ _ ok)rd)).
 assert(space:derives J(ArithmeticReadbackCommonChain.capacities(syntax_bound Q)(normal_bound Q)(rn f W))).
 { unfold W;rewrite ArithmeticUniformSubstitutionReadback.readback_limit_rename;apply ArithmeticReadbackCommonChain.capacity. }
 pose(old:=ArithmeticReadbackCommonChain.export J _ _ _ _ (rn f W)R N H T(dep c(X 0))(X(slot c))(rn f d)(rn f z)input models space).
 eapply(at_row J c X Y(rn f W)R N H T(rn f d)(rn f z)_ (carry G start stop J f a route)models old).
 intros K g q y j b machine price result;rewrite ArithmeticDomainSyntax.rename_formula_comp;unfold Y,rr in result;
 rewrite <-ArithmeticDevelopedComponentNormal.depth_ren,!rename_term_comp in result;rewrite rename_term_comp in price.
 exact(go K _ q y j(join _ _ _ _ _ a b)machine price result).
Qed.
End ArithmeticDevelopedComponentPaidRead.
Print Assumptions ArithmeticDevelopedComponentPaidRead.from_read.
