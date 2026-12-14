(** Spend the actual source stamp at any earlier typing occurrence.
    Both forms of the operand query depend on the clock only through the
    available labels and the original carrier bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandDeclarationMaps ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSortGradeInduction ArithmeticCapturedBinderRows
 ArithmeticTypingRowDescent ArithmeticGuardedPlateauDescent ArithmeticHereditaryNormalSyntax ArithmeticCallSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticClauseRenaming ArithmeticClauseFormula
 ArithmeticLocalAssignments ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticExponentLaws
 ArithmeticTypedVariable ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticRankStampNodes ArithmeticDomainSyntax ArithmeticSingleModelSelection ArithmeticDevelopedDeclarationLift ArithmeticQuantifierBlocks ArithmeticFusedOperandQuery ArithmeticFusedPathDeclarationProductClock.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedTypingPoolExtension ArithmeticFusedOperandStamp
 ArithmeticDevelopedCallerComponentGrades ArithmeticClauseAssignments.
Module ArithmeticDevelopedStampPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation sub:=subst_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation Osub:=ArithmeticTypingOffsetParameters.subst_parameters.
Local Abbreviation Oup:=ArithmeticTypingOffsetParameters.up_parameters. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation readrow:=ArithmeticCapturedBinderRows.row.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation width:=ArithmeticFusedOperandQuery.width. Local Abbreviation ask:=ArithmeticFusedOperandQuery.test.
Local Abbreviation slots:=ArithmeticFusedOperandQuery.slots. Local Abbreviation state:=ArithmeticFusedOperandQuery.state.
Local Opaque iterate.


Definition at_clock tick (s:nat->term) (i:nat) := match i with 0 => tick | S _ => s i end.
Lemma observed_later G Q N j tick n C t A
 (leq:derives G(Le j tick))(bound:derives G(Le tick(low Q)))(old:derives G(obs Q N j n C t A)):
 derives G(obs Q N tick n C t A).
Proof.
 apply and_intro;[exact(and_left _ _ _ old)|].
 eapply ArithmeticDevelopedTypingPoolExtension.raise_clock;[exact leq|exact bound|
 exact(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ old)))|exact(and_right _ _ _ old)].
Qed.

Lemma query G Q K N F v r a s tick (leq:derives G(Le(s 0)tick))(bound:derives G(Le tick(low Q)))
 (test:derives G(ask Q K N F v r a(at_clock tick s))):derives G(ask Q K N F v r a s).
Proof.
 apply imp_intro. eapply imp_elim;[apply under;exact test|].
 eapply or_elim;[apply here|apply or_left|apply or_right].
 all:match goal with |-derives (?H::?J) _=>pose(h:=here J H)end.
 all:apply and_intro;[exact(and_left _ _ _ h)|apply and_intro;[apply under,under;exact bound|apply and_intro]].
 all:try exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h))).
 all:eapply observed_later;[apply under,under;exact leq|apply under,under;exact bound|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ h)))].
Qed.

Definition bounded_intro G Q K N F v r j
 (go:forall J f s,mv G J f->(forall i,i<16->derives J(Le(s i)(width(Oren f F)(rn f v))))->
 derives J(Eq(s 0)(rn f j))->derives J(ArithmeticFusedOperandStamp.check(rename_parameters f Q)(rename_parameters f K)
 (rename_parameters f N)(Oren f F)(rn f v)(rr f r)s)):derives G(ArithmeticFusedOperandStamp.row Q K N F v r j).
Proof.
 unfold ArithmeticFusedOperandStamp.row,ArithmeticFusedOperandStamp.point;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply(go _ (fun i=>16+i)Var);[intros X h;apply under,ArithmeticBoundedQuantifierBlocks.push;exact h| |apply here].
 intros i hi;rewrite <-ArithmeticFusedOperandStamp.width_ren;apply under;exact(ArithmeticClauseAssignments.variable_bound 16 _ _ i hi).
Qed.

Theorem smaller G Q K N F v r j tick (leq:derives G(Le j tick))(bound:derives G(Le tick(low Q)))
 (width0:derives G(Le tick(width F v)))(old:derives G(ArithmeticFusedOperandStamp.row Q K N F v r tick)):
 derives G(ArithmeticFusedOperandStamp.row Q K N F v r j).
Proof.
 apply bounded_intro;intros J f s mv0 fits stamp.
 pose proof(mv0 _ old)as top;rewrite ArithmeticFusedOperandStamp.row_ren in top.
 pose proof(mv0 _ width0)as wide;cbn[rename_formula]in wide;rewrite ArithmeticFusedOperandStamp.width_ren in wide.
 eapply(query J _ _ _ _ _ _ (s 15)s(rn f tick));[eapply left_equality;[apply symmetry;exact stamp|exact(mv0 _ leq)]|exact(mv0 _ bound)|].
 eapply(ArithmeticFusedOperandStamp.at_test J _ _ _ _ _ _ (rn f tick)(s 15)(at_clock(rn f tick)s));[exact top|apply eq_reflexivity| |apply fits;lia].
 intros [|i] hi;[exact wide|apply fits;lia].
Qed.

Theorem earlier G Q K N F T R budget v r tick (res:sup G Q K N F T R budget v r)
 (fit:derives G(Le tick(low Q)))(old:derives G(ArithmeticFusedOperandStamp.row Q K N F v r tick)):
 derives G(ArithmeticDevelopedCallerComponentGrades.earlier Q K N F v r tick).
Proof.
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 assert(wide:derives G(Le tick(width F v))).
 { eapply transitive;[exact fit|]. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact qb|].
   eapply transitive with(t:=iterate 1 v);[apply ArithmeticExponentLaws.lower|].
   eapply transitive with(t:=iterate 1200 v);[apply height_monotone;lia|apply ArithmeticDigitBounds.extend_left]. }
 pose proof(renaming _ _ S old)as top;rewrite ArithmeticFusedOperandStamp.row_ren in top.
 pose proof(renaming _ _ S wide)as room;cbn[rename_formula]in room;rewrite ArithmeticFusedOperandStamp.width_ren in room.
 apply all_intro,imp_intro,imp_intro. eapply smaller;[apply under,here|apply under,under;exact(renaming _ _ S fit)|apply under,under;exact room|apply under,under;exact top].
Qed.
End ArithmeticDevelopedStampPrefix.
Print Assumptions ArithmeticDevelopedStampPrefix.smaller.
Print Assumptions ArithmeticDevelopedStampPrefix.earlier.
