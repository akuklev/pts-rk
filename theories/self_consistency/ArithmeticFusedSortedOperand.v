(** At a retained cutoff, reconstruct the scope of the original operand's
    raw substitution in the destination. Its physical history then yields
    the operand query at its own earlier stamp, inside the fixed checker
    of the product-formation induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCapturedBinderRows ArithmeticTypedEnvironmentSyntax ArithmeticProjectedRawInput ArithmeticFusedRetainedPaidReturn ArithmeticFusedRetainedSelectedDomain
 ArithmeticFusedMarkedCallerReturn ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductSite ArithmeticFusedPathDeclarationProductClock
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedSymbolicVariableDepth
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicTargetWindow ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductTrees
 ArithmeticFusedOperandDigitCompact ArithmeticFusedMarkedOperandHistory ArithmeticParallelPassObservation ArithmeticNeutralTraceReadback ArithmeticHereditaryNormalSyntax
 ArithmeticRankStampNodes ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticSubstitutionScope ArithmeticSuperdevelopmentSubstitutionHeight ArithmeticCallBounds ArithmeticSuccessorDeductions
 ArithmeticTypingRowDescent ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticTypingOffsetParameters ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticBinderSkeletonGrammar ArithmeticFiniteComprehension ArithmeticFiniteSetActions.
Module ArithmeticFusedSortedOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation raw Q k u a x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;a;x]).
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation ceiling:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation row:=ArithmeticFusedPathDeclarationProductClock.row.
Local Abbreviation slots:=ArithmeticFusedPathDeclarationProductSite.slots. Local Abbreviation state:=ArithmeticFusedPathDeclarationProductSite.state.
Local Opaque iterate.

Lemma raw_scope G Q K N F T R budget v r n k C D u V a U x (M:=dst F T R)
 (resources:sup G Q K N F T R budget v r)(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))
 (dep:derives G(depth(r 0)k n))(pt:derives G(point Q F r n k C D u V))
 (old:derives G(ty Q(Succ n)C a U))(sub:derives G(raw Q k u a x)):sc G n x.
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready resources).
 pose(bd:=ArithmeticFusedPathDeclarationProductRanks.qsize resources). pose(pay:=ArithmeticFusedPathDeclarationProductRanks.paid resources).
 pose(mq:=and_left _ _ _ rd). pose(mm:=and_left _ _ _ (and_right _ _ _ rd)). pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact resources).
 pose(lim:=ArithmeticFusedPathDeclarationProductRanks.ksize resources).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)(and_right _ _ _ bd))).
 pose(uu:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;u;a;x]1 sub))(and_left _ _ _ bd)).
 pose(aa:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;u;a;x]2 sub))(and_left _ _ _ bd)).
 pose(sa:=ArithmeticFusedMarkedCallerReturn.source_scope _ _ _ _ _ _ _ mq mm(ArithmeticFusedRetainedSelectedDomain.covers _ _ _ _ bd pay)old).
 pose(rk:=original_model _ _ mk). pose(rm:=original_model _ _ mm).
 pose(small:=transitive _ _ _ _ (ArithmeticProjectedRawInput.low_cost G v)(transitive _ _ _ _ (height_monotone 153 1077 ltac:(lia)G v)bs)).
 pose(top:=increasing 652 G v).
 pose(su:=ArithmeticFusedRetainedPaidReturn.scope G M v n u mm(and_left _ _ _ pay)(transitive _ _ _ _ nn top)(transitive _ _ _ _ uu top)
    (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))).
 assert(space:derives G(Le(ArithmeticScopeCarrier.scope_limit(syntax_bound K))(syntax_bound M))).
 {eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.scope|eapply transitive;[apply(monotone 54);exact(and_left _ _ _ lim)|]].
   unfold ceiling;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);lia|exact(and_left _ _ _ pay)]. }
 exists(syntax_bound M),(syntax_table M);split;[exact rm|].
 eapply(ArithmeticSubstitutionScope.scope_substitute G(syntax_bound K)(syntax_bound M)(syntax_table K)(syntax_table M)n k u a x space rk rm
  (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ dep)).
 - eapply ArithmeticProjectedRawInput.small;[exact rk|exact sa|apply ArithmeticSuccessorDeductions.successor_monotone;exact nn|apply successor_right;exact aa|exact small].
 - eapply ArithmeticProjectedRawInput.small;[exact rm|exact su|apply successor_right;exact nn|apply successor_right;exact uu|].
   eapply transitive;[exact small|eapply transitive;[exact(and_left _ _ _ lim)|eapply transitive;[apply(height_monotone 1150 3413);lia|exact(and_left _ _ _ pay)]]].
 - eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[exact(and_left _ _ _ bd)|eapply transitive;[apply increasing|exact bs]]|exact(original_model _ _ mq)|exact rk|exact sub].
Qed.

Theorem at_digit G Q K N Y F T R budget v r n k C D u V a c x pass last len L i y j Z
 (resources:sup G Q K N F T R budget v r)(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (window:derives G(win(ceiling v)C D))(dep:derives G(depth(r 0)k n))(pt:derives G(point Q F r n k C D u V))
 (fit:derives G(Le j(low Q)))(old:derives G(obs Q N j(Succ n)C a(srt c)))(sub:derives G(raw Q k u a x))
 (my:derives G(conditions Y))(fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf Y n y))
 (start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))
 (use:forall J f h,mv G J f->derives J(state(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)
  (ArithmeticTypingOffsetParameters.rename_parameters f F)(rn f v)(rr f r)
  (slots(rn f j)(rn f n)(rn f C)(rn f k)(rn f u)(rn f a)(rn f c)(rn f x)h(rn f y)(rn f D)(rn f V)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(bd:=ArithmeticFusedPathDeclarationProductRanks.qsize resources). pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready resources)).
 pose(orig:=and_left _ _ _ (and_left _ _ _ old)).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 orig)(and_right _ _ _ bd))).
 pose(sx:=raw_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ resources bs dep pt orig sub).
 eapply(ArithmeticFusedOperandDigitCompact.in_checker G Q Y pass v n k u a x last len L i y Z mq my fp(and_left _ _ _ bd)nn sub sx at0 normal start charge K
 (ArithmeticFusedPathDeclarationProductRanks.compact resources)bs bn).
 intros J f h m rd;eapply(use J f h m);unfold state;cbn[slots nth].
 pose proof(m _ old)as orig1;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticArgumentPruning.unary_rename in orig1.
 apply and_intro;[exact(m _ fit)|apply and_intro;[apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ orig1))|exact(and_right _ _ _ orig1)]|]].
 apply and_intro;[exact(and_right _ _ _ (and_left _ _ _ orig1))|apply and_intro;[exact rd|apply and_intro]].
 - pose proof(m _ window)as w;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in w;exact w.
 - apply and_intro;[exact(m _ dep)|lift m pt ArithmeticFusedSymbolicOffsetEvidence.point_ren].
Qed.
End ArithmeticFusedSortedOperand.
Print Assumptions ArithmeticFusedSortedOperand.raw_scope.
Print Assumptions ArithmeticFusedSortedOperand.at_digit.
