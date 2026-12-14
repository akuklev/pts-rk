(** Type the sort operand that the physical beta actually substitutes.
    The earlier caller may use any cutoff, depth, and source context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticTypingLeafValues ArithmeticOperationLeaves
 ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingContext
 ArithmeticNormalizedProgram ArithmeticTypedSourceTransfer ArithmeticTypedSourceLeafPackets ArithmeticFusedCompactVariableOrigin ArithmeticSourceBetaSort ArithmeticSortEndpointTyping
 ArithmeticTreeDeductions ArithmeticLiftedPassCases ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedQuerySource
 ArithmeticDevelopedRootOperand ArithmeticDevelopedSelectedContractum ArithmeticSelectedStampWitness ArithmeticFusedMarkedCallerReturn ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticDevelopedRestoredClassifier ArithmeticCapturedBinderRows ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRootSortOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation srt:=(unary TSort). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation raw M op xs:=(fact(syntax_table M)(Succ(syntax_bound M))op xs).
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers. Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma sweep G q n c l u a (tab:derives G(tables q))(step:derives G(seen q n(srt c)l u a)):derives G(And(Eq u(srt c))(Eq a l)).
Proof.
 eapply(ArithmeticLiftedPassCases.invert G q n(srt c)l u a);[exact tab|exact step|].
 intros J f more rule s en et el eu ea data;rewrite ArithmeticArgumentPruning.unary_rename in et;cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 destruct rule as [[]|[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 apply and_intro;eapply transitivity;[apply symmetry;exact eu|exact et|apply symmetry;exact ea|exact el].
Qed.
Lemma at_sort G P M H n D w V N E x U k c y a z b q W R A
 (mp:derives G(conditions P))(mm:derives G(conditions M))(mh:derives G(conditions H))(wide:derives G(covers M P))(cash:derives G(radius(normal_bound P)M))
 (replace:derives G(ty P n D w V))(old:derives G(ty P N E x U))(source:derives G(Eq x(srt c)))
 (model0:derives G(model W R(Succ W)))(copy:derives G(fact R(Succ W)Substitute[k;w;x;y]))
 (domain:derives G(raw H Substitute[k;w;U;A]))(tq:derives G(tables q))(step:derives G(seen q n y a z b)):
 derives G(And(typed M n D z A)(Eq b a)).
Proof.
 assert(arg:derives G(ty P N E(srt c)U))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 pose(code:=ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mp)arg).
 assert(initial:derives G(Eq y(srt c))).
 { eapply(ArithmeticOperationLeaves.substitution_sort_value G W R(Succ W)k w c y model0);eapply ArithmeticFactTransport.transport;[|exact copy];eqs. }
 assert(dom:derives G(Eq A(srt(nc 0)))).
 { eapply(ArithmeticOperationLeaves.substitution_sort_value G _ _ _ k w(nc 0)A(original_model _ _ mh));eapply ArithmeticFactTransport.transport;[|exact domain];eqs. }
 pose(cfg:=ArithmeticFusedMarkedCallerReturn.include_source G P M mp mm wide).
 pose(wf0:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mp)replace).
 pose(wf:=ArithmeticTypedSourceTransfer.auxiliary G P M ArithmeticNormalizedProgram.Wf[n;D]cfg wf0).
 pose(sm:=ArithmeticTermTowerBounds.height_monotone 256 3413 ltac:(lia)G(normal_bound P)).
 pose(fee:=ArithmeticSortEndpointTyping.funding G M P(normal_bound P)n D c mm mp(transitive _ _ _ _ sm(and_left _ _ _ cash))(transitive _ _ _ _ sm(and_right _ _ _ cash))
 (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 replace)(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 replace)(ArithmeticSourceBetaSort.code _ _ _ _ _ _ arg)).
 pose(leaf:=ArithmeticSortEndpointTyping.any_context G M P n D N E c U fee wf arg).
 assert(st:derives G(seen q n(srt c)a z b))by(eapply ArithmeticFactTransport.transport;[|exact step];eqs).
 pose(fixed:=sweep G q n c a z b tq st). pose(term0:=and_left _ _ _ fixed).
 apply and_intro;[apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ leaf)| |exact(and_right _ _ _ leaf)];eqs|exact(and_right _ _ _ fixed)].
Qed.
Theorem at_run G X M H w D E x U label arg b q F L y a i s c V A h
 (mp:derives G(conditions(obs X)))(mm:derives G(conditions M))(mh:derives G(conditions H))(wide:derives G(covers M(obs X)))(cash:derives G(radius(normal_bound(obs X))M))
 (replace:derives G(ty(obs X)(w 3)D(w 5)V))(old:derives G(ArithmeticDevelopedRootOperand.input X w E x U label arg b))(source:derives G(Eq x(srt c)))
 (machine:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))(domain:derives G(row H(w 3)(w 4)(w 5)U A h A))
 (tq:derives G(tables q))(firing:derives G(run(fields q arg b i)F L(w 3)y a s)):
 derives G(And(typed M(w 3)D(s 0)A)(Eq(s 1)b)).
Proof.
 eapply(at_sort G(obs X)M H(w 3)D(w 5)V(w 0)E x U(w 4)c arg b(s 0)(s 1)q((box w)0)((box w)1)A mp mm mh wide cash replace
   (and_left _ _ _ (and_left _ _ _ old))source(and_left _ _ _ machine)(and_left _ _ _ (and_right _ _ _ old))(and_left _ _ _ domain)tq).
 exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ firing))).
Qed.
End ArithmeticDevelopedRootSortOperand.
Print Assumptions ArithmeticDevelopedRootSortOperand.at_run.
