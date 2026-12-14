(** Compare a literal sort with the strict return induction at the original operand grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFusedSortGradeInduction ArithmeticWorkerBodyLabelledLambda
 ArithmeticFusedCompactVariableOrigin ArithmeticNeutralClassifierReadback ArithmeticSortEndpointTyping ArithmeticFusedSpineSortResult
 ArithmeticNormalConstructors ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticReadbackConstructors ArithmeticNumericConstructors
 ArithmeticProjectedRawInput ArithmeticAuxiliaryScope ArithmeticScopeCarrier ArithmeticSuperdevelopmentSubstitutionHeight ArithmeticFusedZeroSelection ArithmeticOperationLeaves ArithmeticModelCarrier
 ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticTypingContext ArithmeticNaturalFunctionality ArithmeticTreeDeductions
 ArithmeticFusedRetainedCalleeFormation ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFusedLowerSortSubstitution ArithmeticCapturedBinderRows ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry
 ArithmeticFusedReturnGradeInduction ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticTypingFunctionality.
Module ArithmeticDevelopedLowerSortReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation q:=ArithmeticNormalizedProgram.query. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified. Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.
Local Abbreviation receipt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation ra:=ArithmeticNormalizedProgram.ReadA. Local Abbreviation rd:=ArithmeticNormalizedProgram.ReadN.
Local Abbreviation rn:=rename_term. Local Opaque iterate.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Local Abbreviation past:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation script:=(unary CVar(atom TSort)).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.

Lemma at_row G M v n D y A t u ca i c cv raw0 d
 (mm:derives G(conditions M))(bs:derives G(Le(iterate 512 v)(syntax_bound M)))(bn:derives G(Le(iterate 512 v)(normal_bound M)))
 (nn:derives G(Le n v))(dd:derives G(Le D v))(yy:derives G(Le y v))(aa:derives G(Le A v))(cc:derives G(Le c v))
 (ann:derives G(sorted M n D A ca i))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (body:derives G(typed M(Succ n)(xt D A)t(srt c)))(number:derives G(num M c cv))
 (normal:derives G(nf M n u))(subj:derives G(row M n Zero y t raw0 d u)):
 derives G(ArithmeticCapturedLowerEntry.row M(slots n D y A(srt c)u(srt c)ca i(nc 0)Zero)t raw0 d(srt c)script).
Proof.
 pose(w:=iterate 256 v). pose(room:=ArithmeticFusedLowerSortSubstitution.cost_bound G v n D A c nn dd aa cc).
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

 pose(wf0:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ nm(and_left _ _ _ arg)).
 pose(target:=ArithmeticFusedSpineSortResult.at_index G M M n D c cv
 (ArithmeticSortEndpointTyping.funding G M M w n D c mm mm ss sn(transitive _ _ _ _ nn top)(transitive _ _ _ _ dd top)(transitive _ _ _ _ cc top))wf0 number).
 assert(scopes:forall m,derives G(Le(invoke Scope[m;srt c])w)->derives G(fact(syntax_table M)(Succ(syntax_bound M))Scope[m;srt c])).
 { intros z h;eapply(ArithmeticScopeConstructors.leaf _ false);[exact rm|exact number|apply eq_reflexivity|exact(transitive _ _ _ _ h sw)]. }
 assert(su:ArithmeticProjectedRawInput.scoped G n y).
 { exists(syntax_bound M),(syntax_table M);split;[exact rm|].
   eapply(ArithmeticAuxiliaryScope.normal_scope G true _ _ _ _ _ _ n y(reflexive _ _)rm rm nm(and_right _ _ _ arg)).
   eapply(ArithmeticScopeCarrier.head_bound G v);[|exact nn|exact yy].
   eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.scope|].
   eapply transitive;[apply(height_monotone _ 512);lia|exact bs]. }
 assert(raw:derives G(fact(syntax_table M)(Succ(syntax_bound M))Substitute[Zero;y;srt c;srt c])).
 { eapply(ArithmeticFusedLowerSortSubstitution.sort_sub G M w n y c mm(transitive _ _ _ _ nn top)(transitive _ _ _ _ yy top));[|eapply transitive;[apply(height_monotone 153 256);lia|exact ss]|exact su|apply scopes];
   apply small;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]. }
 assert(read:derives G(ArithmeticTypedSourcePackets.read M n(srt c)(unary CVar(atom TSort))(srt c))).
 { eapply ArithmeticReadbackConstructors.atomic;[exact nm|eapply(ArithmeticReadbackConstructors.leaf _ false);[exact nm|apply scopes|]|].
   all:try(eapply transitive;[|exact nw]);apply small;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]. }

 unfold ArithmeticCapturedLowerEntry.row;apply and_intro;[exact arg|apply and_intro;[apply and_intro;[exact(and_left _ _ _ ann)|exact na]|apply and_intro;[exact body|apply and_intro;[exact lit|apply and_intro;[exact target|apply and_intro;[exact normal|apply and_intro;[exact(and_right _ _ _ ann)|apply and_intro;[exact zero_num|apply and_intro;[exact subj|apply and_intro;assumption]]]]]]]]].
Qed.
Theorem at_read G M N v n D y A t u ca i c cv a av parent
 (mm:derives G(conditions M))(mn:derives G(inc M N))(bs:derives G(Le(iterate 512 v)(syntax_bound M)))(bn:derives G(Le(iterate 512 v)(normal_bound M)))
 (nn:derives G(Le n v))(dd:derives G(Le D v))(yy:derives G(Le y v))(aa:derives G(Le A v))(cc:derives G(Le c v))
 (ann:derives G(sorted M n D A ca i))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (body:derives G(typed M(Succ n)(xt D A)t(srt c)))(number:derives G(num M c cv))
 (subj:derives G(receipt M n y t u))(normal:derives G(nf M n u))(seen:derives G(sorted M n D u a av))
 (ih:derives G(past M N parent))(strict:derives G(Le(Succ i)parent)):derives G(And(Eq c a)(Eq cv av)).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 _);[|exact subj].
 unfold ArithmeticQuantifierBlocks.raise;pose(f:=fun j:nat=>2+j).
 match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(Add(syntax_bound M)(normal_bound M))H);pose(received:=here K H)end.
 pose(P:=rename_parameters f M);pose(Q:=rename_parameters f N).
 assert(cfg:derives J(conditions P))by(lift m mm conditions_rename).
 assert(incl:derives J(inc P Q))by(lift m mn ArithmeticTypedSourceTransfer.includes_rename).
 assert(fund:derives J(Le(iterate 512(rn f v))(syntax_bound P)))by(pose proof(m _ bs)as p;cbn[rename_formula]in p;rewrite iterate_rename in p;exact p).
 assert(fee:derives J(Le(iterate 512(rn f v))(normal_bound P)))by(pose proof(m _ bn)as p;cbn[rename_formula]in p;rewrite iterate_rename in p;exact p).
 pose proof(m _ body)as typed0;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in typed0.
 pose proof(m _ number)as num0;unfold num,ArithmeticTypedSourcePackets.nat_value in num0;rewrite fact_rename in num0.
 pose(sample:=at_row J P(rn f v)(rn f n)(rn f D)(rn f y)(rn f A)(rn f t)(rn f u)(rn f ca)(rn f i)(rn f c)(rn f cv)(Var 1)(Var 0)
 cfg fund fee(m _ nn)(m _ dd)(m _ yy)(m _ aa)(m _ cc)ltac:(lift m ann ArithmeticWorkerBodyLabelledLambda.sorted_rename)ltac:(lift m na ArithmeticHereditaryNormalSyntax.normal_rename)
 ltac:(lift m arg ArithmeticFusedCompactVariableOrigin.typed_ren)typed0 num0 ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)received).
 pose(s:=slots(rn f n)(rn f D)(rn f y)(rn f A)(srt(rn f c))(rn f u)(srt(rn f c))(rn f ca)(rn f i)(nc 0)Zero).
 pose(judgment:=ArithmeticFusedReturnGradeInduction.lower J P Q(rn f parent)s(rn f t)(Var 1)(Var 0)(srt(rn f c))script
 ltac:(lift m ih ArithmeticFusedReturnGradeInduction.prior_ren)(m _ strict)sample).
 pose proof(m _ seen)as seen0;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in seen0.
 pose(wanted:=ArithmeticTypedSourceTransfer.auxiliary J P Q ArithmeticNormalizedProgram.Typing _ incl(and_left _ _ _ seen0)).
 pose(models:=and_left _ _ _ (and_right _ _ _ incl)).
 pose(eq0:=ArithmeticTypingFunctionality.grade_unique J(normal_bound Q)(syntax_bound Q)(syntax_table Q)(normal_table Q)(rn f n)(rn f D)(rn f u)(rn f c)(rn f a)(and_left _ _ _ models)(and_right _ _ _ models)judgment wanted).
 cbn [rename_formula];apply and_intro;[exact eq0|eapply ArithmeticNaturalFunctionality.natural_unique;[exact(original_model _ _ cfg)|exact num0|]].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ seen0)];repeat first[split|apply eq_reflexivity|apply symmetry;exact eq0|exact tt].
Qed.
Inductive witness G M parent : Type :=
 | BySort (ih:derives G(prior M parent))
 | ByReturn N (incl:derives G(inc M N))(ih:derives G(past M N parent)).
Arguments BySort {G M parent} _.
Arguments ByReturn {G M parent} N _ _.
Definition later G M parent J f (m:ArithmeticSourceModelWitnesses.extends G J f)(ih:witness G M parent):
 witness J(rename_parameters f M)(rn f parent).
Proof. destruct ih as [ih|N incl ih].
 - apply BySort;lift m ih ArithmeticFusedSortGradeInduction.prior_ren.
 - eapply(ByReturn(rename_parameters f N));[lift m incl ArithmeticTypedSourceTransfer.includes_rename|lift m ih ArithmeticFusedReturnGradeInduction.prior_ren].
Defined.
Theorem compare G M v n D y A t u ca i c cv a av parent
 (mm:derives G(conditions M))(bs:derives G(Le(iterate 512 v)(syntax_bound M)))(bn:derives G(Le(iterate 512 v)(normal_bound M)))
 (nn:derives G(Le n v))(dd:derives G(Le D v))(yy:derives G(Le y v))(aa:derives G(Le A v))(cc:derives G(Le c v))
 (ann:derives G(sorted M n D A ca i))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (body:derives G(typed M(Succ n)(xt D A)t(srt c)))(number:derives G(num M c cv))
 (subj:derives G(receipt M n y t u))(normal:derives G(nf M n u))(seen:derives G(sorted M n D u a av))
 (ih:witness G M parent)(strict:derives G(Le(Succ i)parent)):derives G(And(Eq c a)(Eq cv av)).
Proof. destruct ih as [ih|N incl ih].
 - exact(ArithmeticFusedLowerSortSubstitution.domain G M v n D y A t u ca i c cv a av parent mm bs bn nn dd yy aa cc ann na arg body number subj seen ih strict).
 - exact(at_read G M N v n D y A t u ca i c cv a av parent mm incl bs bn nn dd yy aa cc ann na arg body number subj normal seen ih strict).
Qed.
End ArithmeticDevelopedLowerSortReturn.
Print Assumptions ArithmeticDevelopedLowerSortReturn.at_read.
