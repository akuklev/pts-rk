(** Bound the image of a scoped term uniformly in the length of an
    insertion prefix using its original node count and sort support. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticTermNodesProgram ArithmeticBoundedTermNodes ArithmeticWorkerBodySortSupport
 ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodySortSeed ArithmeticFusedIndexedProductStart ArithmeticFusedPathAnnotation
 ArithmeticOffsetShapePreservation ArithmeticOffsetScope ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin.
Module ArithmeticDevelopedInsertionShape.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation low q:=(ArithmeticTypingOffsetParameters.src_bound q). Local Abbreviation src q:=(ArithmeticTypingOffsetParameters.src_original q).
Local Abbreviation scoped q n t:=(fact(src q)(Succ(low q)) Scope[n;t]).
Local Abbreviation mass:=ArithmeticWorkerBodyRankOneResult.mass. Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation ceiling:=ArithmeticWorkerBodyRankOneResult.ceiling. Local Abbreviation shape:=ArithmeticFusedPathAnnotation.shape.
Local Abbreviation models:=ArithmeticFusedPathAnnotation.models. Local Abbreviation node_size:=ArithmeticFusedIndexedProductStart.node_size.
Local Abbreviation sort_size:=ArithmeticFusedIndexedProductStart.sort_size. Local Abbreviation cp P:=(ArithmeticOffsetSubstitutionSetup.coherence(ArithmeticTypingOffsetParameters.substitutions P)).
Local Abbreviation cb P:=(ArithmeticOffsetShiftCoherenceSetup.completion_bound(cp P)).
Local Abbreviation ib P:=(ArithmeticOffsetSubstitutionSetup.source_bound(ArithmeticTypingOffsetParameters.substitutions P)).
Local Abbreviation it P:=(ArithmeticOffsetSubstitutionSetup.source_table(ArithmeticTypingOffsetParameters.substitutions P)).
Definition state P w N H V T n t:=And(scoped P n t)(And(shape w N H V T t)(Le t(code w))).
Definition cap w:=ArithmeticScopePolynomialRecovery.capacity(ArithmeticScopeCarrier.scope_limit(Add w(code w))).
Definition seed G q w n u nt st (mq:derives G(valid q))
 (mn:derives G(ArithmeticTermNodesProgram.model(node_size q w)nt))(ms:derives G(ArithmeticWorkerBodySortSupport.model(sort_size q w)st))
 (source:derives G(scoped q n u))(bn:derives G(Le n w))(bu:derives G(Le u w)):
 derives G(And(models q w(node_size q w)nt(sort_size q w)st)(state q w(node_size q w)nt(sort_size q w)st n u)).
Proof.
 pose proof (ArithmeticTypingOffsetModels.scope_original G q mq) as syntax.
 pose proof (ArithmeticTypingOffsetModels.old_scope_fact G q Scope [n;u] mq source) as sc.
 assert (bm:derives G (Le w (ArithmeticWorkerBodyRankOneResult.mass w))) by (eapply transitive;[apply successor_right,reflexive|apply ArithmeticWorkerBodyRankOneResult.image_mass]).
 assert (cn:derives G (ArithmeticBoundedTermNodes.entry (node_size q w) nt (ArithmeticWorkerBodyRankOneResult.mass w) u)) by
 (eapply (ArithmeticWorkerBodyRankOneResult.input_count G (ArithmeticTypingOffsetParameters.scope_bound q) (ArithmeticTypingOffsetParameters.scope_table q) _ _ n u);[exact syntax|exact mn|apply ArithmeticAdditionCancellation.extend_right|exact sc|eapply transitive;[exact bu|exact bm]]).
 assert (sp:derives G (ArithmeticWorkerBodySortSupport.fact (sort_size q w) st (ArithmeticWorkerBodyRankOneResult.ceiling w) u)) by
 (eapply (ArithmeticWorkerBodySortSeed.seed G (ArithmeticTypingOffsetParameters.scope_bound q) (ArithmeticTypingOffsetParameters.scope_table q));[exact syntax|exact ms|apply ArithmeticAdditionCancellation.extend_right|
 eapply transitive;[exact bu|eapply transitive;[exact bm|apply ArithmeticDigitBounds.extend_left]]|exact sc]).
 apply and_intro;[unfold ArithmeticFusedPathAnnotation.models;apply and_intro;[exact mn|apply and_intro;[apply ArithmeticDigitBounds.extend_left|apply and_intro;[exact ms|apply ArithmeticDigitBounds.extend_left]]]|].
 apply and_intro;[exact source|apply and_intro;[apply and_intro;assumption|]].
 eapply (ArithmeticWorkerBodyRankOneResult.price G (ArithmeticTypingOffsetParameters.scope_bound q) (ArithmeticTypingOffsetParameters.scope_table q) (node_size q w) nt (sort_size q w) st w n u);[apply and_intro;[exact syntax|apply and_intro;[exact mn|exact ms]]|exact sc|exact sp|exact cn|exact bn].
Qed.
Definition step G P w N H V T n k d t u (m:derives G(valid P))(aux:derives G(models P w N H V T))
 (old:derives G(state P w N H V T n t))(cutoff:derives G(Le k n))(amount:derives G(Le d(ArithmeticTypingOffsetParameters.amount P)))
 (shift:derives G(off P k d t u))(depth:derives G(Le(Add n d)w))(space:derives G(Le(cap w)(low P))):
 derives G(state P w N H V T(Add n d)u).
Proof.
 pose(prior:=and_left _ _ _ (and_right _ _ _ old)).
 pose proof (ArithmeticTypingOffsetModels.coherence_conditions G P m) as mc.
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions G P m) as ms.
 pose proof (ArithmeticTypingOffsetModels.input_original G P m) as mi.
 pose(sc:=ArithmeticTypingOffsetModels.scope_input_fact G P Scope [n;t] m (ArithmeticTypingOffsetModels.old_scope_fact G P Scope [n;t] m (and_left _ _ _ old))).
 pose proof (transitive _ _ _ _ amount (ArithmeticTypingOffsetModels.amount_input_bound G P m)) as bd.
 pose proof (ArithmeticOffsetSubstitutionSetup.offset_capacity G _ ms) as cap.
 pose proof (ArithmeticOffsetShiftCoherenceSetup.completion_model G _ mc) as completion.
 pose (p:=ArithmeticOffsetShapePreservation.Parameters (cp P) (ib P) (it P) n k t N H (ArithmeticWorkerBodyRankOneResult.mass w) V T (ArithmeticWorkerBodyRankOneResult.ceiling w)).
 assert (sm:derives G (ArithmeticOffsetShapePreservation.models p)).
 { unfold ArithmeticOffsetShapePreservation.models,p;cbn [ArithmeticOffsetShapePreservation.offsets ArithmeticOffsetShapePreservation.source_bound ArithmeticOffsetShapePreservation.source ArithmeticOffsetShapePreservation.cutoff ArithmeticOffsetShapePreservation.depth ArithmeticOffsetShapePreservation.subject ArithmeticOffsetShapePreservation.node_bound ArithmeticOffsetShapePreservation.nodes ArithmeticOffsetShapePreservation.mass ArithmeticOffsetShapePreservation.support_bound ArithmeticOffsetShapePreservation.support ArithmeticOffsetShapePreservation.payload].
   do 5 (apply and_intro;[assumption|]). exact aux. }
 pose proof (ArithmeticOffsetShapePreservation.preserve G p d u sm prior bd shift) as shu.
 pose proof (ArithmeticOffsetScope.scope_offset G _ _ _ n k d t u mc mi cap
   (ArithmeticOffsetSubstitutionSetup.offset_scope_capacity G _ ms) bd cutoff sc shift) as scu.
 assert (bu:derives G (Le u (ArithmeticWorkerBodyRankOneResult.code w))).
 { eapply (ArithmeticWorkerBodyRankOneResult.price G (cb P) (ArithmeticOffsetShiftCoherenceSetup.completion_table (cp P)) N H V T w (Add n d) u);
   [apply and_intro;[exact completion|apply and_intro;field aux]|exact scu
   |exact (and_right _ _ _ shu)|exact (and_left _ _ _ shu)|exact depth]. }
 apply and_intro;[|apply and_intro;assumption].
 eapply(ArithmeticScopePolynomialRecovery.from_fields _ _ _ _ _ (Add w(code w)) (Add n d) u completion (ArithmeticTypingOffsetSetup.source_original _ _ m)space scu).
 - eapply transitive;[exact depth|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[exact bu|apply ArithmeticDigitBounds.extend_left].
Qed.
End ArithmeticDevelopedInsertionShape.
Print Assumptions ArithmeticDevelopedInsertionShape.seed.
Print Assumptions ArithmeticDevelopedInsertionShape.step.
