(** Type an application-free sort-classified source at an existing physical
    read. The original read can have any length and any certificate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedSourceTreeSetup ArithmeticFusedPathDeclarationAllocation ArithmeticSourceBinderOffsets
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSortedOperandTyping
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicTargetWindow ArithmeticFusedCompactVariableOrigin ArithmeticTypingRowDescent ArithmeticRankStampNodes
 ArithmeticBinderSkeletonCertified ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer ArithmeticFusedSourceTreeEntry ArithmeticSourceModelWitnesses
 ArithmeticTypingFunctionality ArithmeticTypedModelSyntax ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticNormalizedProgram ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticParallelPassObservation.
Module ArithmeticFusedSourceTreeReadTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort). Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation budget:=ArithmeticFusedPathDeclarationAllocation.budget.
Local Abbreviation input:=ArithmeticSourceBinderOffsets.input. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Opaque iterate.

Lemma include G Q M v k (mq:derives G(conditions Q))(mm:derives G(conditions M))(sx:derives G(Le(syntax_bound Q)v))(nx:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate k v)(syntax_bound M)))(bn:derives G(Le(iterate k v)(normal_bound M))):derives G(inc Q M).
Proof. apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mq|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mm|apply and_intro]];
 eapply transitive;[exact sx|eapply transitive;[apply increasing|exact bs]|exact nx|eapply transitive;[apply increasing|exact bn]]. Qed.

Theorem at_source G Q Z v n D u A g i t c x h out (paid:derives G(budget Q Z v))(start:derives G(input Q n D u A g i))
 (old:derives G(typed Q(Succ n)(xt D A)t(srt c)))(tree:derives G(pure(normal_bound Q)t))(rd:derives G(row Q n Zero u t x h out)):
 derives G(ty Z n D out(srt c)).
Proof.
 eapply(ArithmeticFusedSourceTreeSetup.supply G Q Z v n D u A g i _ paid start);intros J f F T R K m M r rs pt mm up bs bn.
 rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose(Q1:=rename_parameters f Q). pose(v1:=rn f v). pose(mq:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs). pose(bound:=ArithmeticFusedPathDeclarationProductRanks.qsize rs).
 pose(inside:=include J Q1 K v1 1077 mq mk(and_left _ _ _ bound)(and_right _ _ _ bound)bs bn).
 pose proof(m _ rd)as row0;rewrite ArithmeticCapturedBinderRows.row_ren in row0.
 pose proof(m _ old)as body;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in body.
 pose(ss:=ArithmeticFusedPathDeclarationProductSite.slots(low Q1)(rn f n)(xt(rn f D)(rn f A))Zero(rn f u)(rn f t)(rn f c)(rn f x)(rn f h)(rn f out)(rn f D)(rn f A)).
 assert(st:derives J(ArithmeticFusedPathDeclarationProductSite.state Q1 K Q1 F v1 r ss)).
 { unfold ArithmeticFusedPathDeclarationProductSite.state;cbn[ss ArithmeticFusedPathDeclarationProductSite.slots nth].
   apply and_intro;[apply reflexive|apply and_intro;[apply and_intro;[exact(and_left _ _ _ body)|apply ArithmeticTypingRowDescent.from_typing;[exact mq|exact(and_left _ _ _ body)]]|]].
   apply and_intro;[exact(and_right _ _ _ body)|apply and_intro;[apply and_intro;[exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Substitute _ inside(and_left _ _ _ row0))|
    exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ inside(and_right _ _ _ row0))]|]].
   apply and_intro;[apply ArithmeticFusedSymbolicTargetWindow.initial|apply and_intro;[apply arithmetic,addition_zero|exact pt]].
   eapply transitive;[exact(m _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1(and_left _ _ _ (and_left _ _ _ start))))|eapply transitive;[exact(and_right _ _ _ bound)|apply increasing]]. }
 pose(value:=ArithmeticFusedSortedOperandTyping.at_tree J Q1 K Q1 F T R(wide v1)v1 r ss rs st ltac:(lift m tree ArithmeticBinderSkeletonCertified.pure_rename)).
 exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ up value).
Qed.

Theorem grade G Q n D u A g i t c x h out d (mq:derives G(conditions Q))(start:derives G(input Q n D u A g i))
 (old:derives G(typed Q(Succ n)(xt D A)t(srt c)))(tree:derives G(pure(normal_bound Q)t))(rd:derives G(row Q n Zero u t x h out))
 (observed:derives G(ty Q n D out(srt d))):derives G(Eq c d).
Proof.
 pose(v:=Add(syntax_bound Q)(normal_bound Q)).
 eapply(ArithmeticSourceModelWitnesses.with_model G(iterate 3590 v));intros J f R N T B m _ _ _ _ mm.
 rewrite iterate_rename in mm. pose(w:=iterate 3590(rn f v)). pose(M:=ArithmeticTypedModelSyntax.instance w R N T B).
 pose(Q1:=rename_parameters f Q). pose(mq1:=ltac:(lift m mq conditions_rename):derives J(conditions Q1)).
 pose(sx:=m _ (ArithmeticAdditionCancellation.extend_right G(syntax_bound Q)(normal_bound Q))).
 pose(nx:=m _ (ArithmeticDigitBounds.extend_left G(syntax_bound Q)(normal_bound Q))).
 pose(bs:=ArithmeticTypedModelSyntax.syntax_cover J w). pose(bn:=ArithmeticTypedModelSyntax.normal_cover J w).
 pose(incl:=include J Q1 M(rn f v)3590 mq1 mm sx nx bs bn).
 pose proof(m _ old)as body;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in body.
 pose proof(m _ observed)as dest;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in dest.
 eapply(ArithmeticTypingFunctionality.grade_unique J _ _ _ _ (rn f n)(rn f D)(rn f out)(rn f c)(rn f d)(original_model _ _ mm)(normal_model _ _ mm)).
 - eapply(at_source J Q1 M(rn f v)(rn f n)(rn f D)(rn f u)(rn f A)(rn f g)(rn f i)(rn f t)(rn f c)(rn f x)(rn f h)(rn f out)).
   + unfold budget,ArithmeticFusedPathDeclarationAllocation.budget;repeat first[exact mq1|exact mm|exact sx|exact nx|exact bs|exact bn|apply and_intro].
   + lift m start ArithmeticSourceBinderOffsets.input_ren.
   + exact body.
   + lift m tree ArithmeticBinderSkeletonCertified.pure_rename.
   + lift m rd ArithmeticCapturedBinderRows.row_ren.
 - exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ incl dest).
Qed.
End ArithmeticFusedSourceTreeReadTyping.
Print Assumptions ArithmeticFusedSourceTreeReadTyping.at_source.
Print Assumptions ArithmeticFusedSourceTreeReadTyping.grade.
