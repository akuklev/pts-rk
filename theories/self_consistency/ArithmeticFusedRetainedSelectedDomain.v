(** The selected declaration's full classifier has a literal substitution
    in the designated checker at every retained cutoff. Its domain row
    therefore reads the actual annotation of the exposed callee. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedMarkedChildReturn ArithmeticFusedZeroBinderPrice ArithmeticFusedZeroSelection ArithmeticTermTowerBounds ArithmeticFusedSymbolicDeclarationRead ArithmeticScopeCarrier ArithmeticNormalCallBounds
 ArithmeticFusedMarkedCallerReturn ArithmeticFusedPathDeclarationHead ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticTypingOffsetParameters ArithmeticFusedPathDeclarationGap ArithmeticFusedPathDeclarationSelected ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedRetainedPaidReturn ArithmeticFusedSelectedSortHead ArithmeticProjectedRawInput ArithmeticSelectedVariableClassifier ArithmeticModelCarrier
 ArithmeticRankStampNodes ArithmeticDigitBounds ArithmeticCallBounds ArithmeticSourceModelWitnesses ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticSubstitutionNodeView ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation ArithmeticGuardedPriceActions
 ArithmeticQuoteOutputSyntax ArithmeticFusedOuterCompareRows ArithmeticCapturedBinderRows ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets.
Module ArithmeticFusedRetainedSelectedDomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi).
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Local Abbreviation cover_cost:=ArithmeticFusedMarkedChildReturn.width.
Lemma covers G Q M v (a:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds Q v))(b:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius v M)):
 derives G(ArithmeticFusedMarkedCallerReturn.covers M Q).
Proof.
 pose(h:=ArithmeticFusedZeroBinderPrice.two cover_cost _ ArithmeticFusedMarkedChildReturn.width_sub eq_refl G(syntax_bound Q)(normal_bound Q)v(and_left _ _ _ a)(and_right _ _ _ a)).
 assert(cap:derives G(Le(cover_cost(syntax_bound Q)(normal_bound Q))(iterate 3413 v)))by(eapply transitive;[exact h|apply height_monotone;vm_compute;lia]).
 apply and_intro;eapply transitive;[exact cap|exact(and_left _ _ _ b)|exact cap|exact(and_right _ _ _ b)].
Qed.

Theorem classifier G Q F T A budget v r p q root s D C V0 name X
 (n:=s 0)(k:=s 2)(u:=s 3)(M:=dst F T A)(base:basis G Q F T A budget v r p q root s D C)
 (pt:derives G(point Q F r n k(s 1)D u V0))(idx:derives G(raw Q Natural[name;k]))(fn:derives G(ty Q(Succ n)(s 1)(var name)X)):
 derives G(raw M Substitute[k;u;X;V0]).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationHead.ready base). pose(live:=ArithmeticFusedPathDeclarationHead.physical base).
 pose(bd:=ArithmeticFusedPathDeclarationHead.small base). pose(pay:=ArithmeticFusedPathDeclarationHead.funds base).
 pose(mq:=and_left _ _ _ rd). pose(mm:=and_left _ _ _ (and_right _ _ _ rd)).
 pose(st:=and_left _ _ _ live). pose(hit:=and_left _ _ _ (and_right _ _ _ live)).
 pose(age:=ArithmeticFusedSymbolicVariableDepth.full _ _ _ _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationHead.start base))hit).
 assert(cut:derives G(Le k n))by(eapply right_equality;[exact age|apply ArithmeticDigitBounds.extend_left]).
 pose(box:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ st).
 pose(src:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))))).
 pose(uu:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;u;s 4;s 6]1 src))(and_left _ _ _ bd)).
 pose(nn:=transitive _ _ _ _ (and_left _ _ _ box)(and_right _ _ _ bd)).
 pose(xx:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 fn)(and_right _ _ _ bd)).
 pose(top:=increasing 652 G v).
 pose(su:=ArithmeticFusedRetainedPaidReturn.scope G M v n u mm(and_left _ _ _ pay)(transitive _ _ _ _ nn top)(transitive _ _ _ _ uu top)
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))).
 pose(sx:=ArithmeticFusedSelectedSortHead.classifier_scope _ _ _ _ _ _ _ mq mm(covers _ _ _ _ bd pay)fn).
 pose(lk:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ mq idx fn)).
 pose(tr:=ArithmeticFusedPathDeclarationSelected.travel _ _ _ _ _ _ _ _ _ _ _ _ _ rd (ArithmeticFusedPathDeclarationHead.cut0 base)(ArithmeticFusedPathDeclarationHead.ctx base)hit).
 pose(last:=ArithmeticFusedPathDeclarationSelected.at_lookup _ _ _ _ _ _ _ tr lk).
 pose(first0:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ pt))).
 pose(fit:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ rd
   (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[s 1;k;X]1 lk)))).
 eapply(ArithmeticProjectedRawInput.observe G v n k u X _ su sx cut nn uu xx).
 intros J g x m [R mr sub _ _];rewrite fact_rename.
 pose(eq0:=ArithmeticFusedPathDeclarationGap.cancel J(ArithmeticTypingOffsetParameters.rename_parameters g F)(rn g(r 0))(rn g k)(rn g(r 3))(rn g V0)(rn g X)
   (iterate 153(rn g v))R(rn g u)x ltac:(lift m (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))) ArithmeticTypingOffsetSetup.conditions_rename)
   mr(m _ fit)ltac:(lift m (ArithmeticFusedPathDeclarationSelected.scope_root _ _ _ _ _ _ _ rd) ArithmeticTypingOffsetOrigin.type_scope_rename)
   ltac:(lift m first0 ArithmeticTypingOffsetOrigin.offset_rename)ltac:(lift m last ArithmeticTypingOffsetOrigin.offset_rename)sub).
 pose proof(m _ (and_left _ _ _ pay))as cash;cbn[rename_formula]in cash;rewrite iterate_rename in cash.
 eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[apply(height_monotone 153 3413);lia|exact cash]|exact mr|
  exact(original_model _ _ ltac:(lift m mm conditions_rename))|eapply ArithmeticFactTransport.transport;[|exact sub];eqs].
Qed.

Lemma domain G M k u U V A B (mm:derives G(conditions M))(whole:derives G(raw M Substitute[k;u;pi U V;pi A B])):
 derives G(raw M Substitute[k;u;U;A]).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3(syntax_bound M));[|exact(ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.PiNode
   (syntax_bound M)(syntax_table M)k u U V(pi A B)(original_model _ _ mm)whole)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite fact_rename.
 match goal with |- derives (?h::?c) _=>pose(ds:=here c h)end.
 pose proof(and_left _ _ _ ds)as e;unfold ArithmeticClauseFormula.up in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose(ea:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ e)).
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ds)))];eqs.
Qed.

Lemma quote_domain G M v n A (mm:derives G(conditions M))(cash:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius v M))
 (nn:derives G(Le n v))(aa:derives G(Le A v))(norm:derives G(nf M n A)):
 derives G(ArithmeticQuoteOutputSyntax.certificate true(normal_bound M)(normal_table M)n A).
Proof.
 eapply(ArithmeticFusedDomainQuotation.quote G M v n A mm);[| |exact nn|exact aa|exact norm].
 - eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticPolynomialWorkerScope.capacity_subst eq_refl G v v(reflexive _ _))|].
     eapply transitive;[apply(height_monotone _ 3413);vm_compute;lia|exact(and_left _ _ _ cash)].
 - eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticGuardedPriceActions.fused_domain_quotation_capacity_subst eq_refl G v v(reflexive _ _))|].
     eapply transitive;[apply(height_monotone _ 3413);vm_compute;lia|exact(and_right _ _ _ cash)].
Qed.

Lemma read_domain G M v n k u U A Z (mm:derives G(conditions M))(cash:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius v M))
 (nn:derives G(Le n v))(aa:derives G(Le A v))(norm:derives G(nf M n A))(op:derives G(raw M Substitute[k;u;U;A]))
 (use:forall J g h,mv G J g->derives J(row(rename_parameters g M)(rn g n)(rn g k)(rn g u)(rn g U)(rn g A)h(rn g A))->derives J(rename_formula g Z)):derives G Z.
Proof.
 eapply(ArithmeticFusedOuterCompareRows.open_quote G M n A).
 - exact(quote_domain G M v n A mm cash nn aa norm).
 - intros J g m h rd;eapply(use J g h m);apply and_intro;[lift m op fact_rename|exact rd].
Qed.
End ArithmeticFusedRetainedSelectedDomain.
Print Assumptions ArithmeticFusedRetainedSelectedDomain.classifier.
Print Assumptions ArithmeticFusedRetainedSelectedDomain.read_domain.
