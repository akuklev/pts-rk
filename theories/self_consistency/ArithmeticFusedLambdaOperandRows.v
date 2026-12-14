(** Project a lambda and its actual functional classifier in one compact
    checker. The original lambda rule supplies the domain's numeral; the
    physical rows preserve both occurrences of the lifted replacement. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTypingInversion ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticTypingFunctionality
 ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticFusedPathDeclarationHead ArithmeticFusedRetainedSelectedDomain ArithmeticFusedPathDeclarationRawPrice ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedSelectedSortHead ArithmeticFusedRetainedPaidReturn ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedMarkedChildReturn
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticDiscreteOrder ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticCapturedBinderRows ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticFusedZeroBinderPrice ArithmeticQuoteOutputSyntax ArithmeticFusedDomainQuotation ArithmeticFusedOuterCompareRows ArithmeticGuardedPriceActions ArithmeticPolynomialWorkerScope
 ArithmeticGreedyBoundedEndpoint ArithmeticFusedZeroHead ArithmeticHereditaryNormalSyntax ArithmeticGreedyLocalPrice ArithmeticFusedZeroSelection
 ArithmeticProjectedRawInput ArithmeticCallBounds ArithmeticRawNormalRecovery ArithmeticStructuralCallBounds ArithmeticTypedSourceTransfer ArithmeticModelCarrier ArithmeticScopeCarrier.
Module ArithmeticFusedLambdaOperandRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis.
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs). Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma domain_number G Q n D a t T c Z (mq:derives G(conditions Q))(fn:derives G(ty Q n D(lam a t)T))(ann:derives G(ty Q n D a(srt c)))
 (use:forall J f i,mv G J f->derives J(num(rename_parameters f Q)(rn f c)i)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact(ArithmeticTypingInversion.typing_invert G TLam _ _ _ _ _ n D _ T(normal_model _ _ mq)fn)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise.
 pose(f:=fun i=>11+i). pose(P:=rename_parameters f Q).
 match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(m:=ArithmeticSourceModelWitnesses.under_block 11 G(normal_bound Q)H);pose(rule:=here K H)end.
 pose(xs:=[n;D;lam a t;T]). pose(op:=ArithmeticNormalizedProgram.typing_lambda). pose(ty0:=ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing).
 pose(args:=ArithmeticRelativeHornArguments.argument J op(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))ty0
 [Var 0;Var 1;lam(Var 2)(Var 3);pi(Var 4)(Var 5)]xs).
 pose(en:=args 0 eq_refl rule). pose(ed:=args 1 eq_refl rule). pose proof(args 2 eq_refl rule)as lhs;cbn[xs nth]in lhs;unfold ArithmeticClauseFormula.up in lhs;rewrite ArithmeticBinaryConstructors.binary_rename in lhs.
 pose(ea:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ lhs).
 pose(child:=ArithmeticRelativeHornArguments.recursive_premise J op(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing xs)0 ty0[Var 0;Var 1;Var 2;srt(Var 7)]ltac:(cbn;lia)eq_refl rule).
 pose(val0:=ArithmeticRelativeHornArguments.external_premise J op(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing xs)0 Natural[Var 7;Var 8]ltac:(cbn;lia)eq_refl rule).
 assert(one:derives J(ty P(rn f n)(rn f D)(rn f a)(srt(Var 7))))by(eapply ArithmeticFactTransport.transport;[|exact child];eqs).
 pose proof(m _ ann)as two;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in two.
 pose(mm:=ltac:(lift m mq conditions_rename):derives J(conditions P)).
 pose(ec:=ArithmeticTypingFunctionality.grade_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ mm)(normal_model _ _ mm)one two).
 eapply(use J f(Var 8)m);eapply ArithmeticFactTransport.transport;[|exact val0];eqs.
Qed.

Lemma quote G M K v n A (mm:derives G(conditions M))(mk:derives G(conditions K))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (nn:derives G(Le n v))(aa:derives G(Le A v))(nf0:derives G(nf M n A)):
 derives G(ArithmeticQuoteOutputSyntax.certificate true(normal_bound K)(normal_table K)n A).
Proof.
 assert(small:derives G(Le(ArithmeticFusedDomainQuotation.small v)(normal_bound K))).
 {eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticGreedyLocalPrice.small_sub eq_refl G v v(reflexive _ _))|].
  eapply transitive;[apply(height_monotone _ 1077);vm_compute;lia|exact bn]. }
 assert(space:derives G(Le(ArithmeticPolynomialWorkerScope.capacity v)(syntax_bound K))).
 {eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticPolynomialWorkerScope.capacity_subst eq_refl G v v(reflexive _ _))|].
  eapply transitive;[apply(height_monotone _ 1077);vm_compute;lia|exact bs]. }
 eapply(ArithmeticFusedDomainQuotation.quote G K v n A mk space);[|exact nn|exact aa|].
 - eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticGuardedPriceActions.fused_domain_quotation_capacity_subst eq_refl G v v(reflexive _ _))|].
   eapply transitive;[apply(height_monotone _ 1077);vm_compute;lia|exact bn].
 - eapply(ArithmeticRawNormalRecovery.recover G true(normal_bound M)(syntax_table M)(Succ(syntax_bound M))(normal_table M)
   (syntax_bound K)(syntax_table K)(normal_bound K)(normal_table K)(invoke Scope[v;v])n A (normal_model _ _ mm)(original_model _ _ mk)(normal_model _ _ mk)small nf0).
   + exact(ArithmeticPolynomialWorkerScope.from_normal G M v _ _ n A mm(original_model _ _ mk)space nn aa nf0).
   + apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[exact nn|apply ArithmeticStructuralCallBounds.pair_monotone;[exact aa|apply reflexive]]].
Qed.

Theorem classifier G Q K F T R budget v r p q root s D C V0 name a U V A b B x Z
 (M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (mk:derives G(conditions K))(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (pt:derives G(point Q F r n k(s 1)D u V0))(fn:derives G(Eq u(lam A b)))(cls:derives G(Eq V0(pi A B)))(idx:derives G(num Q name k))
 (operator0:derives G(ty Q(Succ n)(s 1)(var name)(pi U V)))(arg:derives G(ty Q(Succ n)(s 1)a U))
 (sub:derives G(raw Q Substitute[k;u;a;x]))(normal:derives G(nf M n A))
 (use:forall J f h,mv G J f->derives J(row(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f U)(rn f A)h(rn f A))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationHead.ready base). pose(bd:=ArithmeticFusedPathDeclarationHead.small base).
 pose(pay:=ArithmeticFusedPathDeclarationHead.funds base). pose(mq:=and_left _ _ _ rd). pose(mm:=and_left _ _ _ (and_right _ _ _ rd)).
 pose(whole0:=ArithmeticFusedRetainedSelectedDomain.classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base pt idx operator0).
 assert(whole:derives G(raw M Substitute[k;u;pi U V;pi A B]))by(eapply ArithmeticFactTransport.transport;[|exact whole0];eqs).
 pose(dom:=ArithmeticFusedRetainedSelectedDomain.domain _ _ _ _ _ _ _ _ mm whole).
 pose(age:=ArithmeticFusedSymbolicVariableDepth.full _ _ _ _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationHead.start base))
  (and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.physical base)))).
 pose(ub:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;u;a;x]1 sub))(and_left _ _ _ bd)).
 pose(aa:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G TLam A b))(left_equality _ _ _ _ fn ub)).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 arg)(and_right _ _ _ bd))).
 pose(top:=increasing 652 G v). pose(su:=ArithmeticFusedRetainedPaidReturn.scope G M v n u mm(and_left _ _ _ pay)(transitive _ _ _ _ nn top)(transitive _ _ _ _ ub top)
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))).
 pose(st:=ArithmeticFusedSelectedSortHead.classifier_scope _ _ _ _ _ _ _ mq mm(ArithmeticFusedRetainedSelectedDomain.covers _ _ _ _ bd pay)arg).
 assert(raw0:derives G(raw K Substitute[k;u;U;A])).
 {eapply(ArithmeticFusedPathDeclarationRawPrice.named G v(syntax_bound K)(syntax_table K)n k u U A(original_model _ _ mk)
   (transitive _ _ _ _ (height_monotone 153 1077 ltac:(lia)G v)bs)(ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age)su st nn ub
   (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 arg)(and_right _ _ _ bd))).
  exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|exact dom]. }
 eapply(ArithmeticFusedOuterCompareRows.open_quote G K n A Z(quote _ _ _ _ _ _ mm mk bs bn nn aa normal)).
 intros J f m h read0;apply(use J f h m);apply and_intro;[lift m raw0 fact_rename|exact read0].
Qed.

End ArithmeticFusedLambdaOperandRows.
Print Assumptions ArithmeticFusedLambdaOperandRows.domain_number.
Print Assumptions ArithmeticFusedLambdaOperandRows.classifier.
