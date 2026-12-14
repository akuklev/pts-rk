(** At the selected call the two compact classifier reads have exactly
    the lambda's domain and codomain. The original predecessor then types
    the actual operand digit in that domain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourcePackets ArithmeticCapturedPairedBinders ArithmeticCapturedBinderRows ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticSourceModelWitnesses ArithmeticFusedBinderSelectedClassifier ArithmeticFusedBinderLexicalScene ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedOperandAtFiring ArithmeticFusedOperandStamp ArithmeticFusedPaidFiringRead ArithmeticNeutralTraceReadback
 ArithmeticFusedMarkedOperandHistory ArithmeticFusedSymbolicVariableDepth ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypingRowDescent
 ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticFusedCompactVariableOrigin ArithmeticTypingOffsetParameters
 ArithmeticTermTowerBounds ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint.
Module ArithmeticFusedBinderSelectedArgument.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar).
Local Abbreviation rs0:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation scene:=ArithmeticFusedBinderLexicalScene.scene.
Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac cap m h:=let z:=fresh in pose proof(m _ h)as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z.
Local Opaque iterate.
Lemma name_row G K n k u X x d y A (r:derives G(row K n k u X x d y))(ex:derives G(Eq x A))(ey:derives G(Eq y A)):
 derives G(row K n k u X A d A).
Proof. apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ r)| |exact(and_right _ _ _ r)];eqs. Qed.
Theorem components G K n k u X Y V0 A B h Z (mk:derives G(conditions K))(vis:derives G(Eq V0(pi A B)))(whole:derives G(row K n k u(pi X Y)V0 h V0))
 (go:forall J f lifted da db,mv G J f->derives J(fact(syntax_table(rename_parameters f K))(Succ(syntax_bound(rename_parameters f K)))Shift[Zero;rn f u;lifted])->
 derives J(row(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f X)(rn f A)da(rn f A))->
 derives J(row(rename_parameters f K)(Succ(rn f n))(Succ(rn f k))lifted(rn f Y)(rn f B)db(rn f B))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticCapturedPairedBinders.one G K false n k u(pi X Y)X Y V0 h V0 Z mk(eq_reflexivity _ _)whole).
 intros J f p m data. pose proof(m _ vis)as shape;cbn[rename_formula]in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 pose(first:=transitivity _ _ _ _ (symmetry _ _ _(and_left _ _ _ data))shape).
 pose(last:=transitivity _ _ _ _ (symmetry _ _ _(and_left _ _ _(and_right _ _ _ data)))shape).
 eapply(go J f(p 0)(p 3)(p 4)m);[field data| |].
 - eapply name_row;[field data|exact(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ first)|exact(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ last)].
 - eapply name_row;[field data|exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ first)|exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ last)].
Qed.

Theorem proper G Q K N F T R budget v r n k C D u V0 name X Y A B a j x pass last len L i y g gv
 (rs:rs0 G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))(pt:derives G(point Q F r n k C D u V0))
 (vis:derives G(Eq V0(pi A B)))(idx:derives G(num Q name k))(op:derives G(ty Q(Succ n)C(var name)(pi X Y)))
 (prev:derives G(stamp Q K N F v r j))(fit:derives G(Le j(low Q)))(old:derives G(obs Q N j(Succ n)C a X))
 (sub:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;a;x]))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf(dst F T R)n y))
 (start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))(formed:derives G(sorted(dst F T R)n D A g gv)):derives G(typed(dst F T R)n D y A).
Proof.
 apply and_intro;[|exact normal].
 pose(short:=height_monotone 306 1077 ltac:(lia)G v).
 eapply(ArithmeticFusedBinderSelectedClassifier.from_copy G Q K N F T R budget v r n k C D u V0 name(pi X Y)a x _ rs place pt idx op sub
 (transitive _ _ _ _ short bs)(transitive _ _ _ _ short bn)).
 intros J f h m whole;rewrite ArithmeticBinaryConstructors.binary_rename in whole.
 pose proof(m _ vis)as shape;cbn[rename_formula]in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 eapply(components _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lift m (ArithmeticFusedPathDeclarationProductRanks.compact rs) conditions_rename)shape whole).
 intros M e ur da db more sh dom cod;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticTypedEnvironmentSyntax.typing_rename.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in dom;repeat rewrite rename_term_comp in dom.
 pose(fg:=fun z=>e(f z)). pose(hop:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose(res:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ hop rs).
 pose proof(hop _ place)as site;rewrite ArithmeticFusedBinderLexicalScene.scene_ren in site.
 pose(age:=and_left _ _ _(and_right _ _ _(and_left _ _ _ site))).
 eapply(ArithmeticFusedOperandAtFiring.at_classifier M(rename_parameters fg Q)(rename_parameters fg K)(rename_parameters fg N)
 (ArithmeticTypingOffsetParameters.rename_parameters fg F)(rn fg T)(rn fg R)(rn fg budget)(rn fg v)(rr fg r)(rn fg j)(rn fg n)(rn fg k)(rn fg C)(rn fg D)
 (rn fg u)(rn fg V0)(rn fg a)(rn fg X)(rn fg x)(rr fg pass)(rn fg last)(rn fg len)(rn fg L)(rn fg i)(rn fg y)(rn fg A)da(rn fg A)(rn fg g)(rn fg gv)
 res ltac:(cap hop bs)ltac:(cap hop bn)(hop _ fit)(and_left _ _ _ site)age ltac:(lift hop pt ArithmeticFusedSymbolicOffsetEvidence.point_ren)
 ltac:(lift hop old ArithmeticFusedPathDeclarationApplicationSource.observed_ren)ltac:(lift hop sub fact_rename)ltac:(lift hop fp ArithmeticParallelPassObservation.frame_rename)
 ltac:(lift hop at0 ArithmeticFusedMarkedOperandHistory.position_ren)ltac:(lift hop normal ArithmeticHereditaryNormalSyntax.normal_rename)(hop _ start)
 ltac:(lift hop charge ArithmeticFusedPaidFiringRead.fields_ren)dom ltac:(lift hop formed ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
 left;lift hop prev ArithmeticFusedOperandStamp.row_ren.
Qed.
End ArithmeticFusedBinderSelectedArgument.
Print Assumptions ArithmeticFusedBinderSelectedArgument.components.
Print Assumptions ArithmeticFusedBinderSelectedArgument.proper.
