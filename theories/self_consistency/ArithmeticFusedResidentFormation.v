(** A predecessor typing stamp in the destination can consume a sorted
    read there. Bound the script by the output component of the query,
    keeping the independent source context and stamp bounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticFusedOperandQuery
 ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedSymbolicOffsetRoot ArithmeticTypedEnvironmentSyntax ArithmeticCapturedBinderRows ArithmeticTypingRowDescent ArithmeticRankStampNodes
 ArithmeticFusedPathDeclarationProductWindow ArithmeticCallBounds ArithmeticPairDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticSuccessorDeductions ArithmeticExponentLaws ArithmeticTypingOffsetParameters ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourceTransfer
 ArithmeticDevelopedClassifierNormal ArithmeticTypedSourceProductTyping.
Module ArithmeticFusedResidentFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation srt:=(unary TSort). Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation place:=ArithmeticFusedOperandScene.scene.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation slots:=ArithmeticFusedOperandQuery.slots.
Local Abbreviation width:=ArithmeticFusedOperandQuery.width. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Opaque iterate.

Theorem sorted_at G Q K N F T R budget v r j n k C D u t c x h y
 (M:=dst F T R)(rs:res G Q K N F T R budget v r)(prev:derives G(stamp Q M N F v r j))
 (geo:derives G(place Q F v r n k C D u))(fit:derives G(Le j(low Q)))(old:derives G(obs Q N j(Succ n)C t(srt c)))
 (rd:derives G(row M n k u t x h y))(pay:derives G(Le h(syntax_bound M)))(value:derives G(Le y(syntax_bound M))):
 derives G(ty M n D y(srt c)).
Proof.
 pose(s:=slots j n k C D u Zero x h y Zero Zero(srt c)c Zero).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs)).
 pose(typed:=and_left _ _ _ (and_left _ _ _ old)).
 pose(src:=fun i=>transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ i typed)qb).
 pose(n0:=ArithmeticCallBounds.forget_successor _ _ _ (src 0)).
 pose(c0:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.right_bound G(atom TSort)c))(src 3)).
 pose(d0:=ArithmeticFusedPathDeclarationProductWindow.tight G v C D(and_left _ _ _ geo)(transitive _ _ _ _ (src 1)(increasing 1150 G v))).
 assert(age:derives G(Le j(iterate 1200 v)))by(eapply transitive;[exact fit|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact qb|
   eapply transitive with(t:=iterate 1 v);[apply ArithmeticExponentLaws.lower|apply height_monotone;lia]]]).
 pose(raw0:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G(syntax_table M)(Succ(syntax_bound M))Substitute[k;u;t;x]i(and_left _ _ _ rd))).
 assert(bounds:forall i,i<15->derives G(Le(s i)(width F v))).
 {intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]] hi;try lia;cbn[s slots nth].
  all:try solve[eapply transitive with(t:=syntax_bound M);[first[exact(raw0 0)|exact(raw0 1)|exact(raw0 3)|exact pay|exact value]|apply ArithmeticAdditionCancellation.extend_right]].
  all:eapply transitive with(t:=iterate 1200 v);[|apply ArithmeticDigitBounds.extend_left].
  all:first[exact age|exact d0|apply zero|eapply transitive;[first[exact n0|exact(src 1)|exact(src 3)|exact c0]|apply increasing]]. }
 pose(test:=ArithmeticFusedOperandStamp.at_test G Q M N F v r j t s prev(eq_reflexivity G j)bounds
 (ArithmeticFusedOperandStamp.subject_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs old)).
 eapply imp_elim;[exact test|apply or_right;unfold ArithmeticFusedOperandQuery.sort_state,s;cbn[slots nth];
 apply and_intro;[exact geo|apply and_intro;[exact fit|apply and_intro;[exact old|apply and_intro;[exact rd|apply eq_reflexivity]]]]].
Qed.

Theorem domain G Q K F T R budget v r j n k C D u f a X U V ca av cb bv tr hc ha x h y
 (M:=dst F T R)(rs:res G Q K M F T R budget v r)(prev:derives G(stamp Q M M F v r j))
 (geo:derives G(place Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (source:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (rd:derives G(row M n k u U x h y))(pay:derives G(Le h(iterate 3157 v)))(value:derives G(Le y(iterate 1451 v))):derives G(sorted M n D y ca av).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs)). pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 pose(lim:=ArithmeticFusedPathDeclarationProductRanks.paid rs).
 pose(typing:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ source))).
 pose(prod:=ArithmeticDevelopedClassifierNormal.fixed _ _ _ _ _ _ _ _ mq mm (ArithmeticFusedPathDeclarationProductRanks.qsize rs)lim typing).
 pose(normal:=and_left _ _ _ (ArithmeticTypedSourceProductTyping.normal_children G M(Succ n)U V mm prod)).
 pose(ou:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ source))).
 pose(original:=ArithmeticFusedPathDeclarationApplicationSource.together _ _ _ _ _ _ _ _ ou normal).
 apply and_intro;[eapply(sorted_at G Q K M F T R budget v r j n k C D u U ca x h y rs prev geo fit original rd)|].
 - eapply transitive;[exact pay|eapply transitive;[apply(height_monotone 3157 3413);lia|exact(and_left _ _ _ lim)]].
 - eapply transitive;[exact value|eapply transitive;[apply(height_monotone 1451 3413);lia|exact(and_left _ _ _ lim)]].
 - eapply ArithmeticTypedSourceTransfer.numeric;[exact(ArithmeticFusedPathDeclarationProductRanks.incl rs)|field source].
Qed.
End ArithmeticFusedResidentFormation.
Print Assumptions ArithmeticFusedResidentFormation.domain.
