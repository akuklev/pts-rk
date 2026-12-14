(** Use the smaller domain-grade induction at a component of a returned
    product. The component is checked as a body whose classifier is its
    literal source sort. Its classifier receipt and sort formation are
    constructed here in the observer that carries the induction row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFusedSortGradeInduction ArithmeticWorkerBodyLabelledLambda
 ArithmeticFusedCompactVariableOrigin ArithmeticNeutralClassifierReadback ArithmeticSortEndpointTyping ArithmeticFusedSpineSortResult
 ArithmeticNormalConstructors ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticReadbackConstructors ArithmeticNumericConstructors
 ArithmeticProjectedRawInput ArithmeticAuxiliaryScope ArithmeticScopeCarrier ArithmeticSuperdevelopmentSubstitutionHeight ArithmeticFusedZeroSelection ArithmeticOperationLeaves ArithmeticModelCarrier
 ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticTypingContext ArithmeticNaturalFunctionality ArithmeticTreeDeductions
 ArithmeticFusedRetainedCalleeFormation ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticCallBounds.
Module ArithmeticFusedLowerSortSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation q:=ArithmeticNormalizedProgram.query. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified. Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.
Local Abbreviation receipt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation ra:=ArithmeticNormalizedProgram.ReadA. Local Abbreviation rd:=ArithmeticNormalizedProgram.ReadN.
Local Abbreviation rn:=rename_term. Local Opaque iterate.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition cost n D A c:=sum [Succ n;xt D A;srt c;invoke Scope[n;srt c];invoke Scope[Succ n;srt c];
 q ArithmeticNormalizedProgram.Normal[n;pi A(srt c)];q ArithmeticNormalizedProgram.AtomicNormal[n;pi A(srt c)];q ra[n;srt c;atom TSort;srt c];q rd[n;srt c;unary CVar(atom TSort);srt c]].
Lemma cost_sub n D A c f:subst_term f(cost n D A c)=cost(subst_term f n)(subst_term f D)(subst_term f A)(subst_term f c).
Proof. unfold cost,sum,q;cbn[fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma cost_bound G v n D A c (nn:derives G(Le n v))(dd:derives G(Le D v))(aa:derives G(Le A v))(cc:derives G(Le c v)):
 derives G(Le(cost n D A c)(iterate 256 v)).
Proof.
 assert(all:forall i,derives G(Le(nth i[n;D;A;c]Zero)v))by(intros [|[|[|[|i]]]];cbn[nth];try assumption;destruct i;apply zero).
 pose proof(expression_bound(cost(Var 0)(Var 1)(Var 2)(Var 3))G _ v all)as bound;rewrite cost_sub in bound.
 eapply transitive;[exact bound|apply height_monotone;vm_compute;lia].
Qed.

Lemma sort_sub G M w n y c (mm:derives G(conditions M))(nn:derives G(Le n w))(yy:derives G(Le y w))(cc:derives G(Le(srt c)w))
 (size:derives G(Le(iterate 153 w)(syntax_bound M)))(su:ArithmeticProjectedRawInput.scoped G n y)
 (ss:derives G(fact(syntax_table M)(Succ(syntax_bound M))Scope[Succ n;srt c])):
 derives G(fact(syntax_table M)(Succ(syntax_bound M))Substitute[Zero;y;srt c;srt c]).
Proof.
 assert(sc:ArithmeticProjectedRawInput.scoped G(Succ n)(srt c))by(exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|exact ss]).
 eapply(ArithmeticProjectedRawInput.observe G w n Zero y(srt c)_ su sc(zero _ _)nn yy cc).
 intros J f x m [S ms sub _ _];rewrite fact_rename;cbn[map];rewrite ArithmeticArgumentPruning.unary_rename in *.
 pose(z:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ ms sub).
 pose proof(m _ size)as room;cbn[rename_formula]in room;rewrite iterate_rename in room.
 pose proof(m _ mm)as cfg;rewrite conditions_rename in cfg.
 eapply ArithmeticModelCarrier.original_fact;[exact room|exact ms|exact(original_model _ _ cfg)|].
 eapply ArithmeticFactTransport.transport;[|exact sub];eqs.
Qed.

Theorem domain G M v n D y A t u ca i c cv d dv rank
 (mm:derives G(conditions M))(bs:derives G(Le(iterate 512 v)(syntax_bound M)))(bn:derives G(Le(iterate 512 v)(normal_bound M)))
 (nn:derives G(Le n v))(dd:derives G(Le D v))(yy:derives G(Le y v))(aa:derives G(Le A v))(cc:derives G(Le c v))
 (ann:derives G(sorted M n D A ca i))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (body:derives G(typed M(Succ n)(xt D A)t(srt c)))(number:derives G(num M c cv))
 (subject:derives G(receipt M n y t u))(observed:derives G(sorted M n D u d dv))
 (ih:derives G(prior M rank))(strict:derives G(Le(Succ i)rank)):derives G(And(Eq c d)(Eq cv dv)).
Proof.
 pose(w:=iterate 256 v). pose(room:=cost_bound G v n D A c nn dd aa cc).
 pose(top:=increasing 256 G v).
 assert(small:forall h,ArithmeticFusedZeroSelection.position h [Succ n;xt D A;srt c;invoke Scope[n;srt c];invoke Scope[Succ n;srt c];
 q ArithmeticNormalizedProgram.Normal[n;pi A(srt c)];q ArithmeticNormalizedProgram.AtomicNormal[n;pi A(srt c)];q ra[n;srt c;atom TSort;srt c];q rd[n;srt c;unary CVar(atom TSort);srt c]]->derives G(Le h w)).
 { intros h pos;eapply transitive;[exact(ArithmeticFusedZeroSelection.component _ _ _ pos)|exact room]. }
 assert(ss:derives G(Le(iterate 256 w)(syntax_bound M)))by(unfold w;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 512);lia|exact bs]).
 assert(sn:derives G(Le(iterate 256 w)(normal_bound M)))by(unfold w;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 512);lia|exact bn]).
 pose(sw:=transitive _ _ _ _ (increasing 256 G w)ss). pose(nw:=transitive _ _ _ _ (increasing 256 G w)sn).
 pose(wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _(normal_model _ _ mm)(and_left _ _ _ body)).
 assert(ready:derives G(ArithmeticFusedSpineSortResult.room M M(Succ n)(xt D A)c)).
 { eapply(ArithmeticSortEndpointTyping.funding _ _ _ w);[exact mm|exact mm|exact ss|exact sn| | |exact(transitive _ _ _ _ cc top)];
   apply small;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]. }
 pose(lit:=ArithmeticFusedSpineSortResult.at_index _ _ _ _ _ _ _ ready wf number).
 pose(rm:=original_model _ _ mm). pose(nm:=normal_model _ _ mm).
 assert(zero_num:derives G(num M(nc 0)Zero))by(apply ArithmeticNumericConstructors.zero;[exact rm|eapply and_left;exact(capacities _ _ mm)]).
 assert(pn:derives G(nf M n(pi A(srt c)))).
 { eapply ArithmeticNormalConstructors.atomic;[exact nm| |eapply transitive;[apply small;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|exact nw]].
   eapply(ArithmeticNormalConstructors.node _ ArithmeticBinaryConstructors.PiNode);[exact nm|exact na|exact(and_right _ _ _ lit)|].
   eapply transitive;[apply small;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|exact nw]. }
 assert(formation:derives G(cert M n D A t(srt c)ca i(nc 0)Zero)).
 { apply and_intro;[exact pn|apply and_intro;[apply and_intro;[exact ann|apply and_intro;[exact(and_left _ _ _ lit)|exact zero_num]]|exact body]]. }
 assert(scopes:forall m,derives G(Le(invoke Scope[m;srt c])w)->derives G(fact(syntax_table M)(Succ(syntax_bound M))Scope[m;srt c])).
 { intros z h;eapply(ArithmeticScopeConstructors.leaf _ false);[exact rm|exact number|apply eq_reflexivity|exact(transitive _ _ _ _ h sw)]. }
 assert(su:ArithmeticProjectedRawInput.scoped G n y).
 { exists(syntax_bound M),(syntax_table M);split;[exact rm|].
   eapply(ArithmeticAuxiliaryScope.normal_scope G true _ _ _ _ _ _ n y(reflexive _ _)rm rm nm(and_right _ _ _ arg)).
   eapply(ArithmeticScopeCarrier.head_bound G v);[|exact nn|exact yy].
   eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.scope|].
   eapply transitive;[apply(height_monotone _ 512);lia|exact bs]. }
 assert(raw:derives G(fact(syntax_table M)(Succ(syntax_bound M))Substitute[Zero;y;srt c;srt c])).
 { eapply(sort_sub G M w n y c mm(transitive _ _ _ _ nn top)(transitive _ _ _ _ yy top));[|eapply transitive;[apply(height_monotone 153 256);lia|exact ss]|exact su|apply scopes];
   apply small;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]. }
 assert(read:derives G(ArithmeticTypedSourcePackets.read M n(srt c)(unary CVar(atom TSort))(srt c))).
 { eapply ArithmeticReadbackConstructors.atomic;[exact nm|eapply(ArithmeticReadbackConstructors.leaf _ false);[exact nm|apply scopes|]|].
   all:try(eapply transitive;[|exact nw]);apply small;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]. }
 pose(rec:=ArithmeticNeutralClassifierReadback.close _ _ _ _ _ _ _ _ _ _ _ raw read).
 pose(s:=fun l=>nth l[n;D;y;A;t;srt c;u;srt c;ca;nc 0;Zero;d;dv]Zero).
 assert(data0:derives G(ArithmeticFusedSortGradeInduction.sample M i s)).
 { apply and_intro;[exact formation|apply and_intro;[exact arg|apply and_intro;[exact observed|apply and_intro;assumption]]]. }
 pose(eq0:=ArithmeticTreeDeductions.unary_injective G TSort c d(ArithmeticFusedSortGradeInduction.lower G M rank i s ih strict data0)).
 apply and_intro;[exact eq0|eapply ArithmeticNaturalFunctionality.natural_unique;[exact rm|exact number|]].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ observed)];repeat first[split|apply eq_reflexivity|apply symmetry;exact eq0|exact tt].
Qed.
End ArithmeticFusedLowerSortSubstitution.
Print Assumptions ArithmeticFusedLowerSortSubstitution.domain.
