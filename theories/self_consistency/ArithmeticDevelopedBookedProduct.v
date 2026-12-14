(** The strict predecessor types the normal endpoint at the same classifier
    that the physical operand reads. Recover its two dependent component
    reads and their formation grades at the caller's counted product. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticCapturedBinderRows
 ArithmeticFusedCompactVariableOrigin ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticFusedRetainedCalleeFormation ArithmeticFusedReturnGradeInduction
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticFusedSymbolicOffsetRoot ArithmeticTypingRowDescent ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticDevelopedPhysicalOperandWorker ArithmeticDevelopedPhysicalOperandTransport
 ArithmeticDevelopedPhysicalOperandPredecessor ArithmeticDevelopedSelectedContractum ArithmeticLiftedPassConstructors ArithmeticProjectedRawInput ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticFusedSymbolicResidualProduct ArithmeticDevelopedSweptClassifier.
Module ArithmeticDevelopedBookedProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation formed:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior. Local Abbreviation prices:=ArithmeticDevelopedPhysicalOperandWorker.prices. Local Abbreviation paid:=ArithmeticDevelopedPhysicalOperandTransport.receipt.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation resources:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation srt:=(unary TSort). Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier. Local Abbreviation booking:=ArithmeticDevelopedPhysicalOperandPredecessor.booking.
Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed. Local Abbreviation classified:=ArithmeticDevelopedSweptClassifier.booked.
Theorem at_booked G B Q K F0 T0 R0 budget w r tick N P Dst q v b X parent E n D a tag idx F l out label s k u x h z A C total value ca i cb j rawBody rawType L H price Z
 (M:=target F0 T0 R0)(mb:derives G(conditions B))(res:resources G Q K M F0 T0 R0 budget w r)
 (prev:derives G(stamp Q K M F0 w r tick))(site:derives G(scene Q F0 w r n Zero E D z))(fit:derives G(Le tick(ord Q)))
 (old:derives G(occ Q tick(Succ n)E C(srt cb)))
 (formed0:derives G(formed M n D A(s 3)C ca i cb j))
 (mn:derives G(inc M N))(bridge:derives G(inc M P))(proper:derives G(prior M N parent))(strict:derives G(Le(Succ i)parent))
 (tab:derives G(ArithmeticLiftedPassConstructors.tables q))(mr:derives G(model(q 3)(q 2)(Succ(q 3))))
 (scope:ArithmeticProjectedRawInput.scoped G n a)
 (actual:derives G(ArithmeticDevelopedSelectedContractum.run(ArithmeticDevelopedSelectedContractum.fields q a tag idx)F l n out label s))
 (advanced:ArithmeticFusedSymbolicClassifierAdvance.advanced G n C(s 0)total value)
 (book:derives G(row B n k u x a h z))(endpoint:derives G(typed M n D z A))
 (source_size:derives G(Le(normal_bound B)X))(run_size:derives G(Le(q 3)X))
 (bs:derives G(Le(it 164 X)(syntax_bound P)))(bn:derives G(Le(it 164 X)(normal_bound P)))
 (cash:derives G(prices P K Dst v b))(nb:derives G(Le(Succ n)b))(tb:derives G(Le(s 3)b))(cbound:derives G(Le C b))
 (clock1:booking G K n z(s 3)rawBody)(clock2:booking G K n z C rawType)
 (head:exposed G n total value L H price)
 (go:forall J f h1 y d V,mv G J f->
 derives J(lower(rename_parameters f N)(slots(rn f n)(rn f D)(rn f z)(rn f A)(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j))(rn f(s 3))(rn f rawBody)h1(rn f rawType)d)->
 derives J(ty(rename_parameters f N)(rn f n)(rn f D)y V)->
 derives J(paid(rename_parameters f Dst)(rn f v)(rn f n)(rn f(s 0))(rn f(s 3))(rn f out)y)->
 derives J(paid(rename_parameters f Dst)(rn f v)(rn f n)(rn f(s 0))(rn f C)(rn f value)V)->
 classified J(slots(rn f n)(rn f D)(rn f z)(rn f A)(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j))
 (rn f(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ head))(rn f(ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ head))
 (rn f(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ head))(it 2202(rn f v))(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticDevelopedPhysicalOperandPredecessor.at_booked G B Q K F0 T0 R0 budget w r tick N P Dst q v b X parent E n D a tag idx F l out label s k u x h z A C total value ca i cb j rawBody rawType Z
  mb res prev site fit old formed0 mn bridge proper strict tab mr scope actual advanced book endpoint source_size run_size bs bn cash nb tb cbound clock1 clock2).
 intros J f h1 y d V m lr typed0 subj cls.
 pose proof(m _ mn)as included;rewrite ArithmeticTypedSourceTransfer.includes_rename in included.
 pose(md:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cash))).
 exact(ArithmeticDevelopedSweptClassifier.at_endpoint_models G n total value L H price head J f(rename_parameters f N)(rename_parameters f Dst)
 (rn f D)(rn f z)(rn f A)(rn f C)y V(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f(s 3))(rn f rawBody)h1(rn f rawType)d(rn f(s 0))(rn f v)(rename_formula f Z)m
 (and_left _ _ _ (and_right _ _ _ included))ltac:(lift m md conditions_rename)lr cls(go J f h1 y d V m lr typed0 subj cls)).
Qed.
End ArithmeticDevelopedBookedProduct.
Print Assumptions ArithmeticDevelopedBookedProduct.at_booked.
