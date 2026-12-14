(** Recover the two original grades at a selected operator directly from
    its declaration and the two offset prefixes. This works for a resident
    application at any cutoff, without recursing on the classifier read. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticTypingFunctionality
 ArithmeticFactTransport ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses
 ArithmeticFusedPathDeclarationProductTransport ArithmeticFusedPathDeclarationMatchedProducts ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedPathDeclarationSourceGrade
 ArithmeticFusedPathDeclarationSelected ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedSymbolicVariableDepth ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypedOffsetPrefix ArithmeticSelectedDeclarationTransport ArithmeticFixedOriginInterpretation
 ArithmeticRankStampNodes ArithmeticTypingContext ArithmeticDiscreteOrder ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderBudget ArithmeticAdditionCancellation.
Module ArithmeticFusedResidentSelectedGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation site:=ArithmeticFusedOperandScene.scene. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation old:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation incl:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation model0:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation get Q C k X:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;X]).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma recode G M n C x n1 D y a i b j (mm:derives G(conditions M))(first:derives G(sorted M n C x a i))
 (at_source:derives G(sorted M n C x b j))(at_target:derives G(sorted M n1 D y b j)):derives G(sorted M n1 D y a i).
Proof.
 pose(code:=ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ mm)(normal_model _ _ mm)(and_left _ _ _ at_source)(and_left _ _ _ first)).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ at_target)];eqs|exact(and_right _ _ _ first)].
Qed.

Lemma match_codes G M n C D U V L H ca av cb bv a i b j (mm:derives G(conditions M))(original:derives G(grades M(Succ n)C U V ca av cb bv))
 (both:derives G(And(grades M(Succ n)C U V a i b j)(grades M n D L H a i b j))):derives G(grades M n D L H ca av cb bv).
Proof.
 pose(src:=and_left _ _ _ both). pose(dest:=and_right _ _ _ both).
 apply and_intro;[exact(recode _ _ _ _ _ _ _ _ _ _ _ _ mm(and_left _ _ _ original)(and_left _ _ _ src)(and_left _ _ _ dest))|
 exact(recode _ _ _ _ _ _ _ _ _ _ _ _ mm(and_right _ _ _ original)(and_right _ _ _ src)(and_right _ _ _ dest))].
Qed.

Lemma move_grades G F T R n0 D0 k n C D Z U V L H g ca av cb bv (M:=dst F T R)
 (mf:derives G(model0 F))(mm:derives G(conditions M))(age:derives G(Eq(Add n0 k)n))
 (src:derives G(pre F n0 D0(Succ k)C))(tgt:derives G(pre F n0 D0 k D))(amount:derives G(Le(Succ k)(ArithmeticTypingOffsetParameters.amount F)))
 (cs:derives G(Le C(seed F)))(ds:derives G(Le D(seed F)))(formed:derives G(ty(old F)n0 D0 Z(srt g)))(normal:derives G(nf(old F)n0 Z))
 (left:derives G(off F Zero(Succ k)Z(pi U V)))(right:derives G(off F Zero k Z(pi L H)))
 (original:derives G(grades M(Succ n)C U V ca av cb bv)):derives G(grades M n D L H ca av cb bv).
Proof.
 eapply(ArithmeticFusedPathDeclarationProductTransport.reflect G F Zero k Z L H _ mf right);intros J f A B m shape _ _.
 rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 pose(F1:=Oren f F). pose(M1:=rename_parameters f M).
 pose proof(m _ left)as l;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename in l.
 pose proof(m _ right)as r;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename in r.
 pose proof(m _ formed)as form;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in form.
 pose proof(m _ original)as actual;rewrite ArithmeticRankedLookupInterfaces.grades_ren in actual.
 eapply(ArithmeticFusedPathDeclarationMatchedProducts.common J F1(rn f n0)(rn f D0)(rn f k)(rn f n)(rn f C)(rn f D)(rn f Z)A B(rn f U)(rn f V)(rn f L)(rn f H)(rn f g)_
 ltac:(lift m mf ArithmeticTypingOffsetSetup.conditions_rename)(m _ age)ltac:(lift m src ArithmeticTypedOffsetPrefix.state_rename)
 ltac:(lift m tgt ArithmeticTypedOffsetPrefix.state_rename)(m _ amount)(m _ cs)(m _ ds) form ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)shape l r).
 intros K h a i b j more joint;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 eapply(match_codes K(rename_parameters h M1)(rn h(rn f n))(rn h(rn f C))(rn h(rn f D))(rn h(rn f U))(rn h(rn f V))(rn h(rn f L))(rn h(rn f H))
 (rn h(rn f ca))(rn h(rn f av))(rn h(rn f cb))(rn h(rn f bv))a i b j);
 [pose proof(m _ mm)as s;rewrite conditions_rename in s;lift more s conditions_rename|lift more actual ArithmeticRankedLookupInterfaces.grades_ren|exact joint].
Qed.

Lemma context_bound G Q K N F T R budget v r n k C D u (rs:res G Q K N F T R budget v r)(loc:derives G(site Q F v r n k C D u))
 (bc:derives G(Le C(normal_bound Q))):derives G(Le D(seed F)).
Proof.
 pose(config:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ config))).
 pose(cap:=transitive _ _ _ _ bc(and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs))).
 pose(price:=ArithmeticFusedPathDeclarationProductWindow.tight G v C D(and_left _ _ _ loc)(transitive _ _ _ _ cap(increasing 1150 G v))).
 eapply transitive;[exact price|eapply transitive;[exact(ArithmeticFusedPathDeclarationProductRanks.credit rs)|]].
 eapply transitive;[apply(increasing 390)|eapply transitive;[exact(and_left _ _ _ (and_right _ _ _ alloc))|
 eapply transitive;[exact(ArithmeticTypingOffsetModels.source_scope_bound _ _ (and_left _ _ _ alloc))|apply ArithmeticAdditionCancellation.extend_right]]].
Qed.

Theorem at_lookup G Q K N F T R budget v r n k C D u Z f U V L H ca av cb bv (M:=dst F T R)
 (rs:res G Q K N F T R budget v r)(loc:derives G(site Q F v r n k C D u))(pt:derives G(point Q F r n k C D u Z))
 (judg:derives G(ty Q(Succ n)C f(pi U V)))(lk:derives G(get Q C k(pi U V)))(vis:derives G(Eq Z(pi L H)))
 (gr:derives G(grades Q(Succ n)C U V ca av cb bv)):derives G(grades M n D L H ca av cb bv).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mq:=and_left _ _ _ cfg). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg)))).
 pose(root:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cfg))))).
 pose(maps:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ loc))). pose(base:=and_left _ _ _ (and_right _ _ _ root)).
 pose(wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mq)judg).
 pose(pre0:=imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ maps)))wf).
 pose(bc:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 judg).
 pose(left:=ArithmeticFusedPathDeclarationSelected.at_lookup _ _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ maps))lk).
 pose(value:=and_left _ _ _ pt).
 assert(right:derives G(off F Zero k(r 3)(pi L H)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ value))];eqs).
 eapply(move_grades G F T R(r 0)(r 1)k n C D(r 3)U V L H(r 7)ca av cb bv mf mm(and_left _ _ _ (and_right _ _ _ loc)) pre0
 (and_left _ _ _ value)(ArithmeticFusedPathDeclarationSourceGrade.amount _ _ _ _ _ _ _ _ cfg(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[C;k;pi U V]1 lk)))
 (ArithmeticFusedPathDeclarationSourcePrefix.room _ _ _ _ _ _ _ _ cfg bc)(context_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs loc bc)
 (and_left _ _ _ base)(and_right _ _ _ base)left right).
 exact(ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ (ArithmeticFusedPathDeclarationProductRanks.incl rs)gr).
Qed.
End ArithmeticFusedResidentSelectedGrades.
Print Assumptions ArithmeticFusedResidentSelectedGrades.at_lookup.
