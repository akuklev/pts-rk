(** Recover the observed sort of a product from its actual substitution
    receipt. The two reads may have different lengths, and the classifier
    has no separate grammar premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSourceBinderOffsets ArithmeticFactTransport
 ArithmeticFusedSortGradeInduction ArithmeticFusedSortCalleeLeaves ArithmeticFusedSourceTreeReadTyping ArithmeticFusedRetainedCalleeFormation ArithmeticFusedCompactVariableOrigin
 ArithmeticBetaProductTyping ArithmeticFusedZeroHead ArithmeticNeutralClassifierReadback ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticBinderSkeletonCertified
 ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticRankedLookupInterfaces ArithmeticCallCongruence.
Module ArithmeticFusedSortGradeProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation sample:=ArithmeticFusedSortGradeInduction.sample. Local Abbreviation answer:=ArithmeticFusedSortGradeInduction.answer.
Local Abbreviation input:=ArithmeticSourceBinderOffsets.input. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma argument G Q i s (mq:derives G(conditions Q))(data:derives G(sample Q i s)):derives G(input Q(s 0)(s 1)(s 2)(s 3)(s 8)i).
Proof.
 pose(cc:=and_left _ _ _ data). pose(gs:=and_left _ _ _ (and_right _ _ _ cc)). pose(da:=and_left _ _ _ gs).
 apply and_intro;[field(and_right _ _ _ data)|apply and_intro;[apply and_intro;[exact(and_left _ _ _ da)|]|exact(and_right _ _ _ da)]].
 exact(ArithmeticFusedZeroHead.first G Q ArithmeticBinaryConstructors.PiNode (s 0)(s 3)(s 5)mq(and_left _ _ _ cc)).
Qed.
Lemma sort_type G Q i s c (mq:derives G(conditions Q))(data:derives G(sample Q i s))
 (tree:derives G(pure(normal_bound Q)(s 4)))(type0:derives G(Eq(s 5)(srt c))):derives G(answer s).
Proof.
 pose(rest:=and_right _ _ _ data). pose(receipts:=and_right _ _ _ (and_right _ _ _ rest)).
 pose(after:=ArithmeticFusedSortCalleeLeaves.sort_read G Q(s 0)(s 2)(s 5)(s 7)c mq(and_right _ _ _ receipts)type0).
 pose(body:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ data))).
 assert(well:derives G(typed Q(Succ(s 0))(xt(s 1)(s 3))(s 4)(srt c)))by
 (apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ body)];eqs|exact(and_right _ _ _ body)]).
 assert(same:derives G(Eq c(s 11))).
 { eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact(and_left _ _ _ receipts)|].
   intros J g x h m op rd. pose(v:=rr g s).
   eapply(ArithmeticFusedSourceTreeReadTyping.grade J(rename_parameters g Q)(v 0)(v 1)(v 2)(v 3)(v 8)(rn g i)(v 4)(rn g c)x h(v 6)(v 11)).
   - lift m mq conditions_rename.
   - lift m (argument _ _ _ _ mq data) ArithmeticSourceBinderOffsets.input_ren.
   - pose proof(m _ well)as w;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in w;exact w.
   - lift m tree ArithmeticBinderSkeletonCertified.pure_rename.
   - apply and_intro;[exact op|exact rd].
   - pose proof(m _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ rest))))as w;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in w;exact w. }
 eapply transitivity;[apply symmetry;exact after|]. unfold unary;eapply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact same].
Qed.
Theorem product G Q i s A B (mq:derives G(conditions Q))(data:derives G(sample Q i s))
 (shape:derives G(Eq(s 4)(pi A B)))(tree:derives G(pure(normal_bound Q)(s 4))):derives G(answer s).
Proof.
 pose(body:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ data))).
 assert(well:derives G(ty Q(Succ(s 0))(xt(s 1)(s 3))(pi A B)(s 5)))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ body)];eqs).
 eapply(ArithmeticBetaProductTyping.sort G Q(Succ(s 0))(xt(s 1)(s 3))A B(s 5)_ mq well).
 intros J g c cv m cls _. rewrite ArithmeticFusedSortGradeInduction.answer_ren.
 exact(sort_type J(rename_parameters g Q)(rn g i)(rr g s)c ltac:(lift m mq conditions_rename)
 ltac:(lift m data ArithmeticFusedSortGradeInduction.sample_ren)ltac:(lift m tree ArithmeticBinderSkeletonCertified.pure_rename)cls).
Qed.
End ArithmeticFusedSortGradeProduct.
Print Assumptions ArithmeticFusedSortGradeProduct.product.
