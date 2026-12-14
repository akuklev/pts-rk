(** Allocate both shape observers and the recovery tables before the
    prefix. The required source width is an elementary expression in the
    original width and standard count. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticDomainSyntax ArithmeticCheckerFacts ArithmeticStandardProgram ArithmeticHeadPathProgram
 ArithmeticTermTowerBounds ArithmeticWorkerBodyRankOneResult ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport ArithmeticStandardRecoveryCapacity
 ArithmeticFixedStandardReadback ArithmeticScopePolynomialRecovery ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticSubstitutionModelRecovery
 ArithmeticFusedIndexedApplicationSquare ArithmeticFusedIndexedApplicationSubstitution ArithmeticFusedIndexedApplicationModels ArithmeticFusedIndexedApplicationBudget
 ArithmeticFusedIndexedProductStart ArithmeticFusedPathAnnotation ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters ArithmeticStandardOffsetSetup
 ArithmeticOffsetReadbackInput ArithmeticDevelopedPrefixState ArithmeticDevelopedPrefixAdvance ArithmeticDevelopedInsertionShape ArithmeticFusedZeroSelection
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedPrefixBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound. Local Abbreviation sp:=ArithmeticTypingOffsetParameters.standards.
Local Abbreviation cost q:=(ArithmeticStandardOffsetSetup.src_bound(sp q)). Local Abbreviation aux q:=(ArithmeticStandardOffsetSetup.src_aux(sp q)).
Local Abbreviation cap:=ArithmeticDevelopedInsertionShape.cap. Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation pool w:=(Add w(code w)). Local Abbreviation size:=ArithmeticSubstitutionModelRecovery.size.
Local Abbreviation scsize:=ArithmeticFusedIndexedApplicationSubstitution.scope_size. Local Abbreviation width:=ArithmeticFusedIndexedApplicationSquare.width.
Local Abbreviation rooms:=ArithmeticFusedIndexedApplicationSquare.room. Local Abbreviation bank:=ArithmeticDevelopedPrefixState.bank.
Local Abbreviation B:=ArithmeticFusedZeroSelection.sum. Local Abbreviation tower:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation small:=ArithmeticFusedIndexedProductStart.node_size. Local Abbreviation sorts:=ArithmeticFusedIndexedProductStart.sort_size.
Definition reserve w j:=B[w;cap w;size(pool w);scsize(pool w);tower ArithmeticStandardRecoveryCapacity.fixed_height(width(pool w)j);tower ArithmeticFixedStandardReadback.fixed_height(width(pool w)j)].
Lemma reserve_ren w j f:rn f(reserve w j)=reserve(rn f w)(rn f j).
Proof. unfold reserve,B,cap,scsize;cbn[fold_right rename_term];rewrite ArithmeticScopePolynomialRecovery.capacity_rename,!ArithmeticScopeCarrier.scope_limit_rename,ArithmeticScopeModelRecovery.capacity_rename,
 !ArithmeticTermTowerBounds.iterate_rename,!ArithmeticFusedIndexedApplicationSquare.width_ren,!ArithmeticSubstitutionModelRecovery.size_rename;cbn[rename_term];
 rewrite ?ArithmeticScopeCarrier.scope_limit_rename;cbn[rename_term];rewrite ?ArithmeticSubstitutionModelRecovery.size_rename;cbn[rename_term];rewrite !ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Definition room G q w j(m:derives G(cfg q))(money:derives G(Le(reserve w j)(low q))):
 derives G(And(Le(cap w)(low q))(rooms q(pool w)j)).
Proof.
 pose(cover:=ArithmeticOffsetReadbackInput.source_capacity G(low q)(cost q)(ArithmeticTypingOffsetSetup.readback_input_capacity G q m)).
 apply and_intro;[|unfold rooms;apply and_intro;[|apply and_intro;[|apply and_intro]]].
 - eapply transitive;[|exact money];unfold reserve;apply ArithmeticFusedZeroSelection.component,ArithmeticFusedZeroSelection.further,ArithmeticFusedZeroSelection.first.
 - eapply transitive;[|exact money];unfold reserve;apply ArithmeticFusedZeroSelection.component;do 2 apply ArithmeticFusedZeroSelection.further;apply ArithmeticFusedZeroSelection.first.
 - eapply transitive;[|exact money];unfold reserve;apply ArithmeticFusedZeroSelection.component;do 3 apply ArithmeticFusedZeroSelection.further;apply ArithmeticFusedZeroSelection.first.
 - eapply transitive;[|exact cover];eapply transitive;[|exact money];unfold reserve;apply ArithmeticFusedZeroSelection.component;do 4 apply ArithmeticFusedZeroSelection.further;apply ArithmeticFusedZeroSelection.first.
 - eapply transitive;[|exact money];unfold reserve;apply ArithmeticFusedZeroSelection.component;do 5 apply ArithmeticFusedZeroSelection.further;apply ArithmeticFusedZeroSelection.first.
Qed.
Definition node_table G B0 target(go:forall J f T,ext G J f->derives J(ArithmeticTermNodesProgram.model(rn f B0)T)->derives J(rename_formula f target)):derives G target.
Proof. eapply ex_elim;[exact(ArithmeticTermNodesProgram.exists_model G B0)|];eapply(go _ S(Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right;apply here]. Qed.
Definition sort_table G B0 target(go:forall J f T,ext G J f->derives J(ArithmeticWorkerBodySortSupport.model(rn f B0)T)->derives J(rename_formula f target)):derives G target.
Proof. eapply ex_elim;[exact(ArithmeticWorkerBodySortSupport.exists_model G B0)|];eapply(go _ S(Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right;apply here]. Qed.
Theorem acquire G q w j target(m:derives G(cfg q))(money:derives G(Le(reserve w j)(low q)))
 (go:forall J f H T X D K,ext G J f->derives J(bank(qr f q)(rn f w)(rn f j)(small(qr f q)(rn f w))H(sorts(qr f q)(rn f w))T X D K)->derives J(rename_formula f target)):derives G target.
Proof.
 eapply(node_table G(small q w)target);intros J f H a sh.
 eapply(sort_table J(rn f(sorts q w))_);intros L g T b sy;pose(fg:=fun i=>g(f i));pose(ab:=join _ _ _ _ _ a b).
 eapply(ArithmeticFusedIndexedApplicationModels.choose L Zero(rn fg(size(pool w)))(rn fg(cost q))(rn fg(aux q))_).
 intros K h more R0 A0 X D S0 tabs;pose(fgh:=fun i=>h(fg i));pose(all0:=join _ _ _ _ _ ab more).
 rewrite !ArithmeticDomainSyntax.rename_formula_comp;eapply(go K fgh(rn h(rn g H))(rn h T)X D S0 all0).
 pose proof(all0 _ m)as mq;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mq.
 pose proof(all0 _ money)as fit;cbn[rename_formula]in fit;rewrite reserve_ren in fit.
 pose(ready:=room K(qr fgh q)(rn fgh w)(rn fgh j)mq fit).
 pose proof((join _ _ _ _ _ b more) _ sh)as nodes;rewrite ArithmeticTermNodesProgram.model_rename in nodes;repeat rewrite rename_term_comp in nodes;
 rewrite ArithmeticFusedIndexedProductStart.node_size_ren in nodes.
 pose proof(more _ sy)as support;rewrite ArithmeticWorkerBodySortSupport.model_rename in support;repeat rewrite rename_term_comp in support;rewrite ArithmeticFusedIndexedProductStart.sort_size_ren in support.
 unfold ArithmeticFusedIndexedApplicationModels.models in tabs;repeat rewrite rename_term_comp in tabs;rewrite ArithmeticSubstitutionModelRecovery.size_rename in tabs;cbn[rename_term]in tabs;rewrite ArithmeticWorkerBodyRankOneResult.code_rename in tabs.
 apply and_intro;[exact mq|apply and_intro;[|apply and_intro;[exact(and_left _ _ _ ready)|apply and_intro;[exact(and_right _ _ _ ready)|]]]].
 - unfold ArithmeticFusedPathAnnotation.models;apply and_intro;[rewrite rename_term_comp;exact nodes|apply and_intro;[apply ArithmeticDigitBounds.extend_left|apply and_intro;[exact support|apply ArithmeticDigitBounds.extend_left]]].
 - apply and_intro;[field tabs|apply and_intro;field tabs].
Qed.
End ArithmeticDevelopedPrefixBudget.
Print Assumptions ArithmeticDevelopedPrefixBudget.acquire.
