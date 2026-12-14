(** A single lower checker holds the two reductions and the original
    declaration when both source terms contain no application. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticFusedSourceTreeFormation ArithmeticFusedSourceTreeReceipts ArithmeticCapturedLowerEntry ArithmeticCapturedDependentApplication
 ArithmeticFusedRetainedCalleeInputs ArithmeticFusedCapturedTreeReturn ArithmeticFusedPathDeclarationTreeApplication ArithmeticFusedSourceTreePaths
 ArithmeticBinderSkeletonCertified ArithmeticFusedPathDeclarationAllocation ArithmeticSourceBinderOffsets ArithmeticFusedCompactVariableOrigin
 ArithmeticParallelPassBounds ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticSourceTypedEndpoint ArithmeticNormalizedProgram
 ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticRankStampNodes ArithmeticFusedHigherReturnCost ArithmeticTypedModelSyntax
 ArithmeticSourceModelWitnesses ArithmeticFusedZeroBinderPrice ArithmeticFusedOperandDigitBudget ArithmeticNeutralSquareHeights ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticFiniteSetActions ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticBinderSkeletonGrammar.
Module ArithmeticFusedSourceTreeEntry.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation dst:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation budget:=ArithmeticFusedPathDeclarationAllocation.budget.
Local Abbreviation decl:=ArithmeticFusedRetainedCalleeInputs.declarations. Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows.
Local Abbreviation limits:=ArithmeticSourceBinderOffsets.limits. Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room.
Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Opaque iterate.

Definition trees Q (s:nat->term)t:=And(pure(normal_bound Q)t)(pure(normal_bound Q)(s 4)).
Lemma trees_ren Q s t f:rename_formula f(trees Q s t)=trees(rename_parameters f Q)(act f s)(rn f t).
Proof. unfold trees;cbn[rename_formula];rewrite !ArithmeticBinderSkeletonCertified.pure_rename;reflexivity. Qed.
Lemma transfer G Q M n D t C (inc:derives G(ArithmeticTypedSourceTransfer.includes Q M))(old:derives G(typed Q n D t C)):
 derives G(typed M n D t C).
Proof. apply and_intro;[exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inc(and_left _ _ _ old))|
 exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ inc(and_right _ _ _ old))]. Qed.

Lemma entry G Q M v (s:nat->term) t p q j L K (rs:derives G(budget Q M v))(size:derives G(Le(Add(syntax_bound M)(normal_bound M))(iterate 3671 v)))
 (source:derives G(decl Q s t))(tree:derives G(trees Q s t))(lp:derives G(frame p))(rp:derives G(frame q))
 (first:derives G(next p(s 0)t(s 2)L j(s 5)))(second:derives G(next q(s 0)(s 4)(s 2)K j(s 6))):derives G(rows M v s t).
Proof.
 pose(mq:=and_left _ _ _ rs). pose(mm:=and_left _ _ _ (and_right _ _ _ rs)).
 pose(bs:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rs))). pose(pay:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rs))).
 assert(inc:derives G(ArithmeticTypedSourceTransfer.includes Q M)).
 { apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mq|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mm|apply and_intro]];
   eapply transitive with(t:=iterate 3590 v);[eapply transitive;[exact(and_left _ _ _ bs)|apply increasing]|field pay|
   eapply transitive;[exact(and_right _ _ _ bs)|apply increasing]|field pay]. }
 pose(arg:=and_left _ _ _ source). pose(operand:=and_left _ _ _ arg).
 pose(body:=and_left _ _ _ (and_right _ _ _ source)). pose(class0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ source))).
 pose(y:=ArithmeticFusedSourceTreeReceipts.at_source G Q M v(s 0)(s 1)(s 2)(s 3)t(s 4)p L j(s 5)rs operand body(and_left _ _ _ tree)lp first).
 pose(z:=ArithmeticFusedSourceTreeReceipts.at_source G Q M v(s 0)(s 1)(s 2)(s 3)(s 4)(srt(s 9))q K j(s 6)rs operand class0(and_right _ _ _ tree)rp second).
 pose(sorted:=ArithmeticFusedSourceTreeFormation.endpoint G Q M v(s 0)(s 1)(s 2)(s 3)(s 7)(s 8)(s 4)(s 9)q K j(s 6)rs arg class0(and_right _ _ _ tree)rp second).
 apply(ArithmeticCapturedLowerEntry.paired G M v s t size);[|exact(and_right _ _ _ y)|exact(and_right _ _ _ z)].
 repeat first[exact sorted|exact(and_left _ _ _ y)|solve[eapply transfer;[exact inc|first[exact operand|exact body|exact class0|field arg]]]
 |solve[eapply(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc);first[field arg|field source]]|apply and_intro].
Qed.

Lemma in_checker G Q M Z v (s:nat->term)t p q j L K (rs:derives G(budget Q M v))(size:derives G(Le(Add(syntax_bound M)(normal_bound M))(iterate 3671 v)))
 (cash:derives G(limits M Z(iterate 3648 v)))(source:derives G(decl Q s t))(tree:derives G(trees Q s t))(lp:derives G(frame p))(rp:derives G(frame q))
 (first:derives G(next p(s 0)t(s 2)L j(s 5)))(second:derives G(next q(s 0)(s 4)(s 2)K j(s 6))):derives G(dst Z(s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 pose(all0:=entry G Q M v s t p q j L K rs size source tree lp rp first second).
 pose(tb:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ source)))).
 eapply(ArithmeticFusedPathDeclarationTreeApplication.choose G(normal_bound Q)t(s 4)_ (and_left _ _ _ tree)(and_right _ _ _ tree)).
 intros J f X m gr mem unused.
 pose proof(m _ all0)as bounded;rewrite ArithmeticCapturedLowerEntry.bounded_ren in bounded.
 eapply(ArithmeticCapturedDependentApplication.open_rows _ _ _ _ _ _ bounded).
 intros H g x h y d more row0;rewrite ArithmeticDomainSyntax.ArithmeticDomainSyntax.rename_formula_comp,ArithmeticSourceTypedEndpoint.typed_ren.
 pose(full:=fun i=>g(f i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 change (derives H(ArithmeticCapturedLowerEntry.row(rename_parameters g(rename_parameters f M))(act g(act f s))(rn g(rn f t))x h y d)) in row0.
 eapply(ArithmeticFusedCapturedTreeReturn.captured H(rename_parameters g(rename_parameters f M))(rename_parameters full Z)(rn full(iterate 3648 v))(act full s)(rr full p)(rr full q)(rn full t)x h y d(rn full j)(rn full L)(rn full K)(rn full(normal_bound Q))(rn g X)).
 - rewrite ArithmeticCapturedBetaEndpoint.ArithmeticCapturedBetaEndpoint.model_comp;lift both cash ArithmeticSourceBinderOffsets.limits_ren.
 - unfold ArithmeticCapturedLowerEntry.row,act,ArithmeticParallelPassBounds.acted in row0 |- *;repeat rewrite rename_term_comp in row0;exact row0.
 - lift both lp ArithmeticParallelPassObservation.frame_rename.
 - lift both rp ArithmeticParallelPassObservation.frame_rename.
 - lift both first ArithmeticTypedSourceParallelContractum.next_rename.
 - lift both second ArithmeticTypedSourceParallelContractum.next_rename.
 - pose proof(more _ gr)as last;rewrite ArithmeticBinderSkeletonGrammar.model_rename,rename_term_comp in last;exact last.
 - apply and_intro;[exact(both _ tb)|pose proof(more _ mem)as last;rewrite ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.member_rename,rename_term_comp in last;exact last].
Qed.

Theorem at_source G Q Z v (s:nat->term)t p q j L K (rs:derives G(budget Q Z v))(large:derives G(room Z v))
 (source:derives G(decl Q s t))(tree:derives G(trees Q s t))(lp:derives G(frame p))(rp:derives G(frame q))
 (first:derives G(next p(s 0)t(s 2)L j(s 5)))(second:derives G(next q(s 0)(s 4)(s 2)K j(s 6))):derives G(dst Z(s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(iterate 3590 v));intros J f R N T A m _ _ _ _ mm.
 rewrite iterate_rename in mm. rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose(w:=iterate 3590(rn f v)). pose(M:=ArithmeticTypedModelSyntax.instance w R N T A).
 pose proof(m _ rs)as paid;rewrite ArithmeticFusedPathDeclarationAllocation.budget_ren in paid.
 pose proof(m _ large)as target;rewrite ArithmeticFusedHigherReturnCost.room_ren in target.
 assert(cap:derives J(ArithmeticFusedPathDeclarationSquarePrice.ArithmeticFusedPathDeclarationSquarePrice.bounds M(iterate 3648(rn f v)))).
 { change 3648 with (58+3590);rewrite iterate_add;apply and_intro.
   - exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticTypedModelSyntax.syntax_limit_subst ArithmeticFusedOperandDigitBudget.syntax_height J w w(reflexive _ _)).
   - exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticTypedModelSyntax.normal_limit_subst ArithmeticNeutralSquareHeights.original_normal J w w(reflexive _ _)). }
 eapply(in_checker J(rename_parameters f Q)M(rename_parameters f Z)(rn f v)(act f s)(rn f t)(rr f p)(rr f q)(rn f j)(rn f L)(rn f K)).
 - apply and_intro;[exact(and_left _ _ _ paid)|apply and_intro;[exact mm|apply and_intro;[field paid|apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]]]].
 - pose(sum0:=ArithmeticFusedZeroBinderPrice.two Add _ (fun _ _ _=>eq_refl)eq_refl J(syntax_bound M)(normal_bound M)(iterate 3648(rn f v))(and_left _ _ _ cap)(and_right _ _ _ cap)).
   eapply transitive;[exact sum0|rewrite <-iterate_add;apply height_monotone;cbn[height];lia].
 - apply and_intro;[exact mm|apply and_intro;[exact(and_left _ _ _ target)|apply and_intro;[field cap|apply and_intro;[field cap|apply and_intro]]]].
   all:rewrite <-iterate_add;eapply transitive with(t:=iterate 10000(rn f v));[apply height_monotone,Nat.leb_le;vm_compute;reflexivity|field target].
 - lift m source ArithmeticFusedRetainedCalleeInputs.declarations_ren.
 - lift m tree trees_ren.
 - lift m lp ArithmeticParallelPassObservation.frame_rename.
 - lift m rp ArithmeticParallelPassObservation.frame_rename.
 - lift m first ArithmeticTypedSourceParallelContractum.next_rename.
 - lift m second ArithmeticTypedSourceParallelContractum.next_rename.
Qed.
End ArithmeticFusedSourceTreeEntry.
Print Assumptions ArithmeticFusedSourceTreeEntry.entry.
Print Assumptions ArithmeticFusedSourceTreeEntry.at_source.
