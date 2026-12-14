(** Original grades and physical component reads at a product-valued beta
    body. The raw operand can still reduce. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceLeafPackets
 ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCapturedBinderRows
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedCompactVariableOrigin ArithmeticFusedResidentSortReturn ArithmeticFusedSortCalleeLeaves
 ArithmeticNeutralClassifierReadback ArithmeticBetaProductTyping ArithmeticTypedSourceProductTyping ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses ArithmeticFusedSymbolicReachedSort ArithmeticSortEndpointTyping ArithmeticTypingLeafValues
 ArithmeticFusedCalleeReadNormal ArithmeticFusedCalleeProductRead ArithmeticFusedPathDeclarationVariableChild ArithmeticFusedSpineLowerDomain
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticTermTowerBounds ArithmeticTypedVariable ArithmeticMaximumFunctionality ArithmeticTypedSortRule
 ArithmeticProductEndpointTyping ArithmeticFusedZeroHead ArithmeticCallBounds ArithmeticPairDeductions ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingLocalConstructors ArithmeticFusedSymbolicSortedChildren ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
Module ArithmeticFusedResidentProductBody.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified. Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation receipt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation room:=ArithmeticFusedPathDeclarationVariableChild.budget.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac budget m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Opaque iterate.

Lemma original G M n D ar ann t B ca av cb bv c U V (mm:derives G(conditions M))(cal:derives G(cert M n D ann t B ca av cb bv))
 (classifier:derives G(receipt M n ar B(srt c)))(shape:derives G(Eq t(pi U V))):derives G(Eq B(srt c)).
Proof.
 pose(old:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cal))).
 assert(tt0:derives G(ty M(Succ n)(xt D ann)(pi U V)B))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 eapply(ArithmeticBetaProductTyping.sort G M(Succ n)(xt D ann)U V B _ mm tt0).
 intros J g a i m origin number;cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ classifier)as rd;rewrite ArithmeticFusedResidentSortReturn.receipt_ren,ArithmeticArgumentPruning.unary_rename in rd.
 exact(transitivity _ _ _ _ origin(ArithmeticFusedSortCalleeLeaves.sort_read J(rename_parameters g M)(rn g n)(rn g ar)(rn g B)(srt(rn g c))a ltac:(lift m mm conditions_rename)rd origin)).
Qed.

Lemma sort_at G M L oldn C n D k u t s c x h y (mm:derives G(conditions M))(pay:derives G(room M L))(nn:derives G(Le n L))(dd:derives G(Le D L))
 (yy:derives G(Le y L))(valid:derives G(wf M n D))(old:derives G(ty M oldn C t(srt c)))(op:derives G(row M n k u t x h y))(shape:derives G(Eq t(srt s))):
 derives G(typed M n D y(srt c)).
Proof.
 pose(val:=ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mm op shape).
 assert(lit:derives G(ty M oldn C(srt s)(srt c)))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 pose(cc:=ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)lit).
 assert(sb:derives G(Le s L))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply left_equality;[apply symmetry;exact val|exact yy]]).
 pose(space:=ArithmeticSortEndpointTyping.funding G M M L n D s mm mm(and_left _ _ _ pay)(and_right _ _ _ pay)nn dd sb).
 pose(ans:=ArithmeticSortEndpointTyping.any_context G M M n D oldn C s(srt c)space valid lit).
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ ans)| |exact(and_right _ _ _ ans)];eqs.
Qed.

Lemma fee G M v i (paid:derives G(fund v M))(fit:i+256<=3413):derives G(room M(iterate i v)).
Proof.
 pose(c:=height_monotone (256+i) 3413 ltac:(lia)G v);rewrite iterate_add in c.
 apply and_intro;eapply transitive;[exact c|exact(and_left _ _ _ paid)|exact c|exact(and_right _ _ _ paid)].
Qed.
Lemma grade G M v c i (mm:derives G(conditions M))(paid:derives G(fund v M))(code:derives G(num M c i))(small:derives G(Le i v)):
 derives G(Le(srt c)(iterate 1200 v)).
Proof.
 pose(bc:=ArithmeticFusedSpineLowerDomain.numeral G M v c i mm(transitive _ _ _ _ (height_monotone 128 3413 ltac:(lia)G v)(and_left _ _ _ paid))code small).
 pose proof(expression_bound(srt(Var 0))G(fun _=>c)(iterate 128 v)(fun _=>bc))as b;rewrite ArithmeticTypedVariable.unary_subst in b.
 eapply transitive;[exact b|rewrite <-iterate_add;apply height_monotone;vm_compute;lia].
Qed.

Lemma extend G M v n D L a i (mm:derives G(conditions M))(paid:derives G(fund v M))
 (nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))(ll:derives G(Le L(iterate 1200 v)))
 (dom:derives G(typed M n D L(srt a)))(code:derives G(num M a i)):
 derives G(And(wf M(Succ n)(xt D L))(And(Le(Succ n)(iterate 1456 v))(Le(xt D L)(iterate 1456 v)))).
Proof.
 pose proof(ArithmeticFusedSymbolicSortedChildren.wf_price G(iterate 1200 v)n D L nn dd ll)as query;rewrite <-iterate_add in query.
 apply and_intro.
 - eapply(ArithmeticTypingLocalConstructors.wf_extension G _ _ _ _ n D L a i);[exact(normal_model _ _ mm)|exact(original_model _ _ mm)|exact(and_left _ _ _ dom)|exact(and_right _ _ _ dom)|exact code|].
   eapply transitive;[exact query|eapply transitive;[apply(height_monotone 1456 3413);lia|exact(and_right _ _ _ paid)]].
 - apply and_intro;eapply transitive;[exact(ArithmeticCallBounds.call_field G(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf)[Succ n;xt D L]0)|exact query|
   exact(ArithmeticCallBounds.call_field G(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf)[Succ n;xt D L]1)|exact query].
Qed.

(** After the two component reads, the source's Maximum row fixes the
    result sort even when the larger component conceals the smaller one. *)
Theorem assemble G M v n D U V L H ann a ai b bi c ci (mm:derives G(conditions M))(paid:derives G(fund v M))
 (nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))(yy:derives G(Le(pi L H)(iterate 1200 v)))(cc:derives G(Le c(iterate 1200 v)))
 (parts:derives G(comp M(Succ n)(xt D ann)U V ci a ai b bi))(number:derives G(num M c ci))
 (left:derives G(typed M n D L(srt a)))(right:derives G(typed M(Succ n)(xt D L)H(srt b))):derives G(typed M n D(pi L H)(srt c)).
Proof.
 pose(pay:=fee G M v 1200 paid ltac:(lia)).
 eapply(ArithmeticProductEndpointTyping.product G M(iterate 1200 v)n D L H a ai b bi c ci mm(and_left _ _ _ pay)(and_right _ _ _ pay)nn dd yy cc left right);
 first[exact number|field parts].
Qed.
End ArithmeticFusedResidentProductBody.
Print Assumptions ArithmeticFusedResidentProductBody.original.
Print Assumptions ArithmeticFusedResidentProductBody.assemble.
