(** The original application rule records both classifiers one typing step
    earlier. Spend the same predecessor twice, including when the original
    classifiers contain applications whose heads change after substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks ArithmeticDevelopedTypingReadClock ArithmeticDevelopedSelectedClassifierPayment
 ArithmeticDevelopedRegisteredOperandClock ArithmeticDevelopedDeclaredComponentGrades ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticTypingFunctionality ArithmeticTypingRowDescent ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticFusedWindowTypeRead.
Module ArithmeticDevelopedTypingClockPayment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation app:=(binary TApp). Local Abbreviation srt:=(unary TSort). Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence. Local Abbreviation line:=ArithmeticDevelopedTypingReadClock.line.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation prices:=ArithmeticDevelopedSelectedClassifierPayment.prices.

Lemma at_predecessor G Q K F T R b v r cap j n k E D u fn x W U V c i h l raw script fee
 (M:=dst F T R)(res:sup G Q K M F T R b v r)(bank:derives G(line Q K M F v r cap j))
 (fit:derives G(Le j(low Q)))(space:derives G(Le u cap))(site:derives G(scene Q F v r n k E D u))
 (rows:derives G(mix Q M j(Succ n)E fn x W U V c i h l raw script fee)):
 derives G(prices K n k u U W).
Proof.
 pose(fields:=and_right _ _ _ (and_right _ _ _ rows)).
 pose(domain:=and_left _ _ _ fields);pose(result0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ fields))).
 pose(operand:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ rows)))).
 pose(norm:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res operand).
 pose(left:=ArithmeticFusedPathDeclarationApplicationSource.together G Q M j(Succ n)E U(srt c) domain norm).
 assert(right:derives G(obs Q M j(Succ n)E W(srt h))).
 { apply and_intro;[apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ result0))|]|exact(and_right _ _ _ result0)].
   exact(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal [Succ n;W](ArithmeticFusedPathDeclarationProductRanks.incl res)
    (and_right _ _ _ (and_left _ _ _ result0))). }
 pose(buy:=fun t A (seen:derives G(obs Q M j(Succ n)E t A))=>ArithmeticDevelopedTypingReadClock.use G Q K M F v r cap j n k E D u t A bank
   (and_intro _ _ _ site(and_intro _ _ _ space(and_intro _ _ _ fit seen)))).
 apply and_intro;[exact(buy U(srt c)left)|apply imp_intro,under;exact(buy W(srt h)right)].
Qed.
Theorem at_application G Q K F T R b v r cap j n k E D u fn x W U
 (M:=dst F T R)(res:sup G Q K M F T R b v r)(prev:derives G(line Q K M F v r cap j))
 (fit:derives G(Le(Succ j)(low Q)))(space:derives G(Le u cap))(site:derives G(scene Q F v r n k E D u))
 (parent:derives G(obs Q M(Succ j)(Succ n)E(app fn x)W))(child:derives G(ty Q(Succ n)E x U)):
 derives G(prices K n k u U W).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(original:=and_intro _ _ _ (and_left _ _ _ (and_left _ _ _ parent))(and_right _ _ _ parent)).
 eapply(ArithmeticFusedPathDeclarationApplicationSource.descend_mixed G Q M j(Succ n)E(app fn x)W fn x _ mq fit
  (ArithmeticFusedPathDeclarationProductRanks.normal res)(and_right _ _ _ (and_left _ _ _ parent))original(eq_reflexivity _ _)).
 intros J f A B ca i cb l raw script fee more rows. rewrite ArithmeticDevelopedSelectedClassifierPayment.prices_ren.
 pose(typed:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ rows)))).
 pose(cfg:=ltac:(lift more mq conditions_rename):derives J(conditions(rm f Q))).
 pose(same:=ArithmeticTypingFunctionality.type_unique J _ _ _ _ _ _ _ _ _ (original_model _ _ cfg)(normal_model _ _ cfg)typed
   ltac:(lift more child ArithmeticTypedEnvironmentSyntax.typing_rename)).
 pose(actual:=ArithmeticDevelopedRegisteredOperandClock.domain J (rm f Q)(rm f M)(rn f j)(Succ(rn f n))(rn f E)(rn f fn)(rn f x)(rn f W)A B ca i cb l raw script fee(rn f U)rows same).
 eapply(at_predecessor J(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f r)(rn f cap)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)
   (rn f fn)(rn f x)(rn f W)(rn f U)B ca i cb l raw script fee (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res)).
 - lift more prev ArithmeticDevelopedTypingReadClock.line_ren.
 - exact(more _ (ArithmeticCallBounds.forget_successor _ _ _ fit)).
 - exact(more _ space).
 - lift more site ArithmeticFusedOperandScene.scene_ren.
 - exact actual.
Qed.
Theorem from_original G X K F T R b v r cap n k E D u fn x W o
 (Q:=ArithmeticSelectedStampWitness.obs X)(M:=dst F T R)(res:sup G Q K M F T R b v r)
 (previous:derives G(line Q K M F v r cap(normal_bound Q)))(space:derives G(Le u cap))(site:derives G(scene Q F v r n k E D u))
 (caller:derives G(ArithmeticOriginalApplicationOccurrences.origin X(Succ n)E fn x W o)):
 derives G(prices K n k u(o 0)W).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(old:=and_left _ _ _ caller).
 assert(typed:derives G(ty Q(Succ n)E(app fn x)W))by field old.
 eapply(at_application G Q K F T R b v r cap(normal_bound Q)n k E D u fn x W(o 0)res previous(reflexive _ _)space site).
 - apply and_intro;[apply and_intro;[exact typed|]|exact(ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mq typed)].
   exact(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal [Succ n;app fn x]
     (ArithmeticFusedPathDeclarationProductRanks.incl res)(and_left _ _ _ old)).
 - field old.
Qed.
End ArithmeticDevelopedTypingClockPayment.
Print Assumptions ArithmeticDevelopedTypingClockPayment.at_application.
Print Assumptions ArithmeticDevelopedTypingClockPayment.from_original.
