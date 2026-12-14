(** When a nested beta returns its argument, the original application and
    operand can have different classifiers. Recover their common classifier
    after substitution from the two subject reads at their common value. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticTypingFunctionality
 ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticTreeCodes
 ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticRankedLookupInterfaces
 ArithmeticFusedOperandQuery ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedPathDeclarationProductRanks ArithmeticTypingRowDescent ArithmeticFusedZeroHead
 ArithmeticDevelopedDeclaredComponentGrades ArithmeticCapturedBinderRows ArithmeticOrderDeductions
 ArithmeticDevelopedSelectedQueryReturn ArithmeticDevelopedEndpointPriceQuery ArithmeticDevelopedSweepPriceQuery
 ArithmeticFusedOccurrenceCopySweepCode ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypingOffsetParameters ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticDevelopedSelectedParentRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation srt:=(unary TSort). Local Abbreviation app:=(binary TApp).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
Local Abbreviation slots:=ArithmeticFusedOperandQuery.slots. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation ep:=ArithmeticDevelopedEndpointPriceQuery.query. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation keep:=ArithmeticFusedOccurrenceCopySweepCode.keeps.
Section Funded.
Context {G Q K F T R budget v r} (M:=dst F T R) (res:sup G Q K M F T R budget v r)
 (paid:derives G(stamp Q K M F v r(ord Q))).
Lemma typed_at_sort n k E D arg t W c i raw h value rawW hW C
 (place:derives G(scene Q F v r n k E D arg))(normal:derives G(nf M(Succ n)t))
 (typed:derives G(ty Q(Succ n)E t W))(subject:derives G(row K n k arg t raw h value))
 (classifier:derives G(row K n k arg W rawW hW C))
 (classified:derives G(ArithmeticWorkerBodyLabelledLambda.sorted M n D C c i)):
 derives G(ty M n D value C).
Proof.
 pose(s:=slots(ord Q)n k E D arg W raw h value rawW hW C c i).
 eapply(ArithmeticFusedOperandStamp.proper G Q K M F T R budget v r(ord Q)t s res paid(eq_reflexivity _ _)).
 unfold ArithmeticFusedOperandQuery.state,s;cbn[slots nth].
 apply and_intro;[exact place|apply and_intro;[apply ArithmeticOrderDeductions.reflexive|apply and_intro]].
 - apply and_intro;[exact(and_intro _ _ _ typed normal)|].
   exact(ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))typed).
 - exact(and_intro _ _ _ subject(and_intro _ _ _ classifier classified)).
Qed.
Lemma typed_at_value n k E D arg t W c i raw h value rawW hW C
 (place:derives G(scene Q F v r n k E D arg))(normal:derives G(nf Q(Succ n)t))
 (typed:derives G(ty Q(Succ n)E t W))(formed:derives G(ty Q(Succ n)E W(srt c)))(grade:derives G(num Q c i))
 (subject:derives G(row K n k arg t raw h value))(classifier:derives G(row K n k arg W rawW hW C)):
 derives G(ty M n D value C).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready res).
 pose(mq:=and_left _ _ _ cfg);pose(inc:=ArithmeticFusedPathDeclarationProductRanks.incl res).
 pose(nW:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res typed).
 pose(w0:=and_intro _ _ _ (and_intro _ _ _ formed nW)(ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mq formed)).
 pose(fit:=ArithmeticOrderDeductions.reflexive G(ord Q)).
 pose(out:=ArithmeticFusedOperandStamp.sorted_at G Q K M F T R budget v r(ord Q)W n k E D arg c rawW hW C res paid place fit w0 classifier).
 eapply(typed_at_sort n k E D arg t W c i raw h value rawW hW C place);[|exact typed|exact subject|exact classifier|].
 - exact(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal [Succ n;t] inc normal).
 - exact(and_intro _ _ _ out(ArithmeticTypedSourceTransfer.numeric G Q M Natural [c;i] inc grade)).
Qed.
End Funded.
Lemma classifier G X K F T R budget v r n k E D arg fn x W o
 pa hp ax hx value cw hw V cu hu U
 (Q:=obs X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D arg))(caller:derives G(orig X(Succ n)E fn x W o))
 (parent:derives G(row K n k arg(app fn x)pa hp value))(child:derives G(row K n k arg x ax hx value))
 (result:derives G(row K n k arg W cw hw V))(domain:derives G(row K n k arg(o 0)cu hu U)):derives G(Eq V U).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(original:=and_left _ _ _ caller);pose(parts:=and_left _ _ _ (and_right _ _ _ caller)).
 pose(norm:=and_left _ _ _ original).
 pose(xnorm:=ArithmeticFusedZeroHead.second G Q ArithmeticBinaryConstructors.AppNode(Succ n)fn x mq norm).
 pose(pr:=typed_at_value res paid n k E D arg(app fn x)W(o 4)(o 5)pa hp value cw hw V place norm
   ltac:(field original)ltac:(field parts)ltac:(field parts)parent result).
 pose(ch:=typed_at_value res paid n k E D arg x(o 0)(o 2)(o 3)ax hx value cu hu U place xnorm
   ltac:(field original)ltac:(field parts)ltac:(field parts)child domain).
 exact(ArithmeticTypingFunctionality.type_unique G _ _ _ _ n D value V U(original_model _ _ mm)(normal_model _ _ mm)pr ch).
Qed.
Theorem on_endpoint G X K Y F T R budget v r n k E D arg fn x W o pa hp ax hx value cu hu U p ar al F0 L y b z c
 (Q:=obs X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D arg))(caller:derives G(orig X(Succ n)E fn x W o))
 (parent:derives G(row K n k arg(app fn x)pa hp value))(child:derives G(row K n k arg x ax hx value))
 (domain:derives G(row K n k arg(o 0)cu hu U))(ey:derives G(Eq z y))(eb:derives G(Eq c b))
 (guard:derives G(keep p n ar al y b))(right:derives G(ep Q K Y E D p n k arg(o 0)ar al(pair y b))):
 derives G(ep Q K Y E D p n k arg W F0 L(pair z c)).
Proof.
 pose(parts:=and_left _ _ _ (and_right _ _ _ caller)).
 assert(sorted:derives G(ty Q(Succ n)E(o 0)(srt(o 2))))by field parts.
 pose(rq:=ArithmeticDevelopedEndpointPriceQuery.use G Q K Y E D p n k arg(o 0)ar al(pair y b)(o 2)cu hu U right sorted domain).
 apply ArithmeticDevelopedEndpointPriceQuery.introduce;intros J f cb raw h V move _ result.
 rewrite ArithmeticCallSyntax.pair_rename.
 pose proof(move _ parent)as parent1;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in parent1.
 pose(eq0:=classifier J(rx f X)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f n)(rn f k)(rn f E)(rn f D)(rn f arg)(rn f fn)(rn f x)(rn f W)(rr f o)
   (rn f pa)(rn f hp)(rn f ax)(rn f hx)(rn f value)raw h V(rn f cu)(rn f hu)(rn f U)
   (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ move res)ltac:(lift move paid ArithmeticFusedOperandStamp.row_ren)
   ltac:(lift move place ArithmeticFusedOperandScene.scene_ren)ltac:(lift move caller ArithmeticOriginalApplicationOccurrences.origin_ren)parent1
   ltac:(lift move child ArithmeticCapturedBinderRows.row_ren)result ltac:(lift move domain ArithmeticCapturedBinderRows.row_ren)).
 pose proof(move _ rq)as answer;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in answer.
 exact(ArithmeticDevelopedSelectedQueryReturn.on_sweep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq0(move _ ey)(move _ eb)ltac:(lift move guard ArithmeticFusedOccurrenceCopySweepCode.keeps_ren)answer).
Qed.
End ArithmeticDevelopedSelectedParentRows.
Print Assumptions ArithmeticDevelopedSelectedParentRows.on_endpoint.
