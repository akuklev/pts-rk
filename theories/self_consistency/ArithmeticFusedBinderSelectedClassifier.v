(** Cancellation of the selected declaration's extra shift gives an exact
    compact read for its whole classifier, including applications in either
    component. The substitution and quotation use the original allocation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTypedSourcePackets ArithmeticFusedBinderSelectedGrades ArithmeticFusedBinderOffsetRoom ArithmeticFusedBinderLexicalScene
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticProjectedBinderOffsets
 ArithmeticFusedPathDeclarationProductRanks ArithmeticProjectedRawInput ArithmeticDevelopedGapPrice ArithmeticFactTransport ArithmeticSourceModelWitnesses
 ArithmeticFusedRetainedPaidReturn ArithmeticFusedRetainedSelectedDomain ArithmeticFusedSelectedSortHead ArithmeticRankStampNodes ArithmeticTermTowerBounds
 ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticCapturedBinderRows ArithmeticCapturedBetaEndpoint
 ArithmeticArgumentPruning ArithmeticProjectedNestedHistories.
Module ArithmeticFusedBinderSelectedClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rs0:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedBinderLexicalScene.scene. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation var:=(unary TVar). Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation out:=ArithmeticDevelopedGapPrice.output.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac fee m h:=let z:=fresh in pose proof(m _ h)as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z.
Local Opaque iterate.

Lemma normal G Q K N F T R budget v r n k C D u V t X (rs:rs0 G Q K N F T R budget v r)
 (place:derives G(scene Q F v r n k C D u))(point:derives G(pt Q F r n k C D u V))(typed:derives G(ty Q(Succ n)C t X)):
 derives G(nf(dst F T R)n V).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready rs).
 pose(mf:=and_left _ _ _(and_left _ _ _(and_right _ _ _(and_right _ _ _ rd)))).
 pose(limits:=ArithmeticFusedBinderOffsetRoom.at_typing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs place typed).
 pose(age:=and_left _ _ _(and_right _ _ _(and_left _ _ _ place))).
 pose(judgments:=ArithmeticProjectedBinderOffsets.interpret G F(r 0)(r 1)(r 2)(r 3)k D u V(r 7)(r 8)
 mf ltac:(field rd)(and_left _ _ _ point)(and_left _ _ _ limits)(and_right _ _ _ limits)).
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _(and_right _ _ _ judgments))];eqs.
Qed.

Definition named G W n k u X y V (raw:val G W n k u X y)(eq0:derives G(Eq y V)):val G W n k u X V.
Proof.
 destruct raw as [S ms sub [I [S0 [mi scope]]] size].
 refine(ArithmeticProjectedRawInput.Value _ _ _ _ _ _ _ S ms _ _ _).
 - eapply ArithmeticFactTransport.transport;[|exact sub];eqs.
 - exists I,S0;split;[exact mi|eapply ArithmeticFactTransport.transport;[|exact scope];eqs].
 - eapply left_equality;[exact eq0|exact size].
Defined.

Theorem at_value G Q K N F T R budget v r n k C D u V name X W y Z (rs:rs0 G Q K N F T R budget v r)
 (place:derives G(scene Q F v r n k C D u))(point:derives G(pt Q F r n k C D u V))(idx:derives G(num Q name k))(op:derives G(ty Q(Succ n)C(var name)X))
 (raw:val G W n k u X y)(nn:derives G(Le n W))(bs:derives G(Le(iterate 306 W)(syntax_bound K)))(bn:derives G(Le(iterate 306 W)(normal_bound K)))
 (go:out G K n k u X V Z):derives G Z.
Proof.
 pose(eq0:=ArithmeticFusedBinderSelectedGrades.raw_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs place point idx op
 (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ raw)(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ raw)).
 eapply(ArithmeticDevelopedGapPrice.fixed G K(dst F T R)W n k u X V Z (ArithmeticFusedPathDeclarationProductRanks.compact rs)
 (and_left _ _ _(and_right _ _ _(ArithmeticFusedPathDeclarationProductRanks.ready rs)))(normal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs place point op)
 bs bn nn(named _ _ _ _ _ _ _ _ raw eq0)go).
Qed.

Theorem from_copy G Q K N F T R budget v r n k C D u V name X t y Z (rs:rs0 G Q K N F T R budget v r)
 (place:derives G(scene Q F v r n k C D u))(point:derives G(pt Q F r n k C D u V))(idx:derives G(num Q name k))(op:derives G(ty Q(Succ n)C(var name)X))
 (actual:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;t;y]))
 (bs:derives G(Le(iterate 306 v)(syntax_bound K)))(bn:derives G(Le(iterate 306 v)(normal_bound K)))(go:out G K n k u X V Z):derives G Z.
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mq:=and_left _ _ _ rd). pose(mm:=and_left _ _ _(and_right _ _ _ rd)).
 pose(bd:=ArithmeticFusedPathDeclarationProductRanks.qsize rs). pose(pay:=ArithmeticFusedPathDeclarationProductRanks.paid rs).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _(transitive _ _ _ _(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 op)(and_right _ _ _ bd))).
 pose(uu:=transitive _ _ _ _(ArithmeticDiscreteOrder.reflects _ _ _(field_bound _ _ _ Substitute[k;u;t;y]1 actual))(and_left _ _ _ bd)).
 pose(xx:=transitive _ _ _ _(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 op)(and_right _ _ _ bd)).
 pose(su:=ArithmeticFusedRetainedPaidReturn.scope G(dst F T R)v n u mm(and_left _ _ _ pay)(transitive _ _ _ _ nn(increasing 652 G v))
 (transitive _ _ _ _ uu(increasing 652 G v))(and_right _ _ _(and_right _ _ _(and_right _ _ _ point)))).
 pose(sx:=ArithmeticFusedSelectedSortHead.classifier_scope _ _ _ _ _ _ _ mq mm(ArithmeticFusedRetainedSelectedDomain.covers _ _ _ _ bd pay)op).
 pose(age:=and_left _ _ _(and_right _ _ _(and_left _ _ _ place))).
 eapply(ArithmeticProjectedRawInput.observe G v n k u X Z su sx(ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age)nn uu xx).
 intros J f x m raw. pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs).
 pose proof(m _ op)as typ;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in typ.
 eapply(at_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs1 ltac:(lift m place ArithmeticFusedBinderLexicalScene.scene_ren)
 ltac:(lift m point ArithmeticFusedSymbolicOffsetEvidence.point_ren)ltac:(let q:=fresh in pose proof(m _ idx)as q;unfold num in q;rewrite fact_rename in q;exact q)typ raw(m _ nn)ltac:(fee m bs)ltac:(fee m bn)).
 intros L g d more row0;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in row0;repeat rewrite rename_term_comp in row0.
 exact(go L _ d(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)row0).
Qed.
End ArithmeticFusedBinderSelectedClassifier.
Print Assumptions ArithmeticFusedBinderSelectedClassifier.at_value.
Print Assumptions ArithmeticFusedBinderSelectedClassifier.from_copy.
