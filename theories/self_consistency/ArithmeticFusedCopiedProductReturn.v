(** At two consecutive original calls the operator child has its own typing
    derivation. Use that product formation to close the copied callee row,
    including when the actual operand and its domain both have high grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDomainSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticGreedyClassifierGrades ArithmeticTypedModelSyntax
 ArithmeticFusedZeroSelection ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda
 ArithmeticParallelPassBounds ArithmeticFusedMarkedCallee ArithmeticFusedMarkedCalleeHistory ArithmeticFusedCallerDigitRead ArithmeticFusedCallerProductTyping
 ArithmeticFusedOuterReadback ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticSourceTypedEndpoint ArithmeticFusedCompactVariableOrigin
 ArithmeticNeutralClassifierReadback ArithmeticTypedSourcePackets ArithmeticParallelPassObservation ArithmeticFusedMarkedOperandHistory
 ArithmeticProjectedRawInput ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceParallelContractum ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticFusedSymbolicReadProduct ArithmeticGreedyBetaInterfaces ArithmeticFusedMarkedCallerReturn ArithmeticFusedSymbolicFiringProduct
 ArithmeticFusedSymbolicClassifierHead.
Module ArithmeticFusedCopiedProductReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation pi:=(binary TPi).
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation target:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation raw P o xs:=(fact(syntax_table P)(Succ(syntax_bound P))o xs). Local Abbreviation inputs:=ArithmeticFusedMarkedCallee.inputs.
Local Abbreviation width:=ArithmeticGreedyClassifierGrades.footprint. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation decl:=ArithmeticFusedMarkedCalleeHistory.declaration. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation receipt P:=(ArithmeticNeutralClassifierReadback.pair(syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation priced:=ArithmeticFusedCallerDigitRead.priced.

Definition result M (s:nat->term) t a b da av db bv x h y j:=
 And (row M s t x h y j) (And (target M(s 0)(s 1)(s 5)(pi a b)(s 9))
 (And (grades M(s 0)(s 1)a b da av db bv)(raw M Maximum [Succ av;bv;s 10]))).
Lemma result_ren M s t a b da av db bv x h y j f:rename_formula f(result M s t a b da av db bv x h y j)=
 result(rename_parameters f M)(act f s)(rn f t)(rn f a)(rn f b)(rn f da)(rn f av)(rn f db)(rn f bv)(rn f x)(rn f h)(rn f y)(rn f j).
Proof. unfold result;cbn [rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticSourceTypedEndpoint.typed_ren,
 ArithmeticBinaryConstructors.binary_rename,ArithmeticRankedLookupInterfaces.grades_ren,fact_rename;reflexivity. Qed.
Definition answer G s t a b da av db bv Z:=forall J f M x h y j,mv G J f->derives J(conditions M)->
 derives J(result M(act f s)(rn f t)(rn f a)(rn f b)(rn f da)(rn f av)(rn f db)(rn f bv)x h y j)->derives J(rename_formula f Z).
Lemma answer_up G s t a b da av db bv Z J f (m:mv G J f)(use:answer G s t a b da av db bv Z):
 answer J (act f s)(rn f t)(rn f a)(rn f b)(rn f da)(rn f av)(rn f db)(rn f bv)(rename_formula f Z).
Proof.
 intros K g M x h y j more mm packet;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 unfold result,row,act in packet;repeat rewrite rename_term_comp in packet.
 exact (use K _ M x h y j (join _ _ _ _ _ m more)mm packet).
Qed.
Lemma transfer_grades G P M n D a b da av db bv (incl:derives G(inc P M))(g:derives G(grades P n D a b da av db bv)):
 derives G(grades M n D a b da av db bv).
Proof.
 apply and_intro;apply and_intro;
 [eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ incl);field (and_left _ _ _ g)|
  eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ incl);field (and_left _ _ _ g)|
  eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ incl);field (and_right _ _ _ g)|
  eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ incl);field (and_right _ _ _ g)].
Qed.

Lemma complete G P K C s t a b da av db bv x h y j Z (eq6:s 6=pi a b)
 (mp:derives G(conditions P))(mk:derives G(conditions K))(mc:derives G(conditions C))(input:derives G(inputs P s t x h y j))
 (tar:derives G(target K(s 0)(s 1)(s 5)(pi a b)(s 9)))(ranks:derives G(grades C(s 0)(s 1)a b da av db bv))
 (use:answer G s t a b da av db bv Z):derives G Z.
Proof.
 pose (w:=ArithmeticFusedZeroSelection.sum [width P;width K;width C]).
 eapply (ArithmeticSourceModelWitnesses.with_model G w);intros J f R N T A m _ _ _ _ mm.
 pose (M:=ArithmeticTypedModelSyntax.instance (rn f w)R N T A).
 assert (incl:forall H,derives G(conditions H)->derives G(Le(width H)w)->derives J(inc(rename_parameters f H)M)).
 { intros H mh b0;exact (ArithmeticGreedyClassifierGrades.inclusion _ _ _ _ _ _ _ ltac:(lift m mh conditions_rename) mm (m _ b0)). }
 pose (ip:=incl P mp ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose (ik:=incl K mk ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose (ic:=incl C mc ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 pose proof(m _ tar) as out;rewrite ArithmeticSourceTypedEndpoint.typed_ren,ArithmeticBinaryConstructors.binary_rename in out.
 pose (common:=ArithmeticFusedOuterReadback.typed J (rename_parameters f K) M _ _ _ _ _ _ _ ik
    (eq_reflexivity _ _)(eq_reflexivity _ _)out).
 pose proof(m _ input)as inp;rewrite ArithmeticFusedMarkedCallee.inputs_ren in inp.
 assert(packet:derives J(row M(act f s)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j))).
 { eapply (ArithmeticFusedMarkedCallee.assemble _ _ _ _ _ _ _ _ _ ip inp).
   unfold act;rewrite eq6,ArithmeticBinaryConstructors.binary_rename;exact common. }
 pose (two:=transfer_grades _ _ _ _ _ _ _ _ _ _ _ ic ltac:(lift m ranks ArithmeticRankedLookupInterfaces.grades_ren)).
 assert (whole:derives J(sorted M(rn f(s 0))(rn f(s 1))(pi(rn f a)(rn f b))(rn f(s 9))(rn f(s 10)))).
 { apply and_intro;[field common|field packet]. }
 apply (use J f M(rn f x)(rn f h)(rn f y)(rn f j)m mm).
 apply and_intro;[exact packet|apply and_intro;[exact common|apply and_intro;[exact two|]]].
 exact (ArithmeticFusedCallerProductTyping.maximum J M M _ _ _ _ _ _ _ _ _ _ mm mm ltac:(field common)whole two).
Qed.

Theorem at_reads G O K P C N n D arg A B F a b ca i cb j da av db bv t x h y d Z
 (s:=slots n D arg A B F(pi a b)ca i cb j)
 (mo:derives G(conditions O))(mk:derives G(conditions K))(mp:derives G(conditions P))(mc:derives G(conditions C))(mn:derives G(conditions N))
 (source:derives G(decl O s t))(argument:derives G(typed K n D arg A))(subject:derives G(receipt P n arg t F x h))
 (classifier:derives G(priced C n D arg B a b da av db bv y d))(product:derives G(target N n D F(pi a b)cb))
 (use:answer G s t a b da av db bv Z):derives G Z.
Proof.
 eapply (ArithmeticFusedMarkedCalleeHistory.from_reads G O K P C s t x h y d Z mo mk mp mc source argument subject(and_left _ _ _ classifier)).
 intros J f M u hu z hz m mm inp.
 pose proof(m _ product)as fixed;rewrite ArithmeticSourceTypedEndpoint.typed_ren,ArithmeticBinaryConstructors.binary_rename in fixed.
 eapply (complete J M(rename_parameters f N)(rename_parameters f C)(act f s)(rn f t)(rn f a)(rn f b)(rn f da)(rn f av)(rn f db)(rn f bv)
   u hu z hz _ ltac:(unfold act,s,slots;cbn [nth];apply ArithmeticBinaryConstructors.binary_rename) mm ltac:(lift m mn conditions_rename) ltac:(lift m mc conditions_rename) inp fixed
   ltac:(lift m (and_right _ _ _ classifier) ArithmeticRankedLookupInterfaces.grades_ren) (answer_up _ _ _ _ _ _ _ _ _ _ _ _ m use)).
Qed.
End ArithmeticFusedCopiedProductReturn.
Print Assumptions ArithmeticFusedCopiedProductReturn.at_reads.
