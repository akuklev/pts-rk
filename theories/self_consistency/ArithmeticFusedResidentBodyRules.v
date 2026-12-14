(** Retype a sort returned by a real beta body, and exclude a returned
    abstraction when the dependent classifier read ends at a sort. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticTermTowerBounds ArithmeticFusedRetainedCalleeFormation
 ArithmeticFusedLambdaComponents ArithmeticFusedSortCalleeLeaves ArithmeticNeutralClassifierReadback ArithmeticFusedResidentSortReturn
 ArithmeticCapturedBinderRows ArithmeticFusedPathDeclarationVariableChild ArithmeticSortEndpointTyping ArithmeticTypedSourceLeafPackets
 ArithmeticTypingLeafValues ArithmeticTypingContext ArithmeticCallBounds ArithmeticPairDeductions ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVariableSource ArithmeticFusedSymbolicDeclarationRead ArithmeticNormalizedFacts
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticSubstitutionVariableCases ArithmeticGuardedReturnOccurrence.
Module ArithmeticFusedResidentBodyRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation lam:=(binary TLam). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation receipt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified. Local Abbreviation room:=ArithmeticFusedPathDeclarationVariableChild.budget.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Theorem sort G M L n D ar ann t B ca av cb bv c y code (mm:derives G(conditions M))(pay:derives G(room M L))
 (nn:derives G(Le n L))(dd:derives G(Le D L))(yy:derives G(Le y L))(cal:derives G(cert M n D ann t B ca av cb bv))
 (subject:derives G(receipt M n ar t y))(classifier:derives G(receipt M n ar B(srt c)))(shape:derives G(Eq t(srt code))):
 derives G(ty M n D y(srt c)).
Proof.
 pose(val:=ArithmeticFusedSortCalleeLeaves.sort_read G M n ar t y code mm subject shape).
 pose(t0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cal))).
 assert(old:derives G(ty M(Succ n)(xt D ann)(srt code)B))by(eapply ArithmeticFactTransport.transport;[|exact t0];eqs).
 pose(type0:=ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)old).
 pose(ec:=ArithmeticFusedSortCalleeLeaves.sort_read G M n ar B(srt c)(nc 0)mm classifier(symmetry _ _ _ type0)).
 pose(wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)
 (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ cal))))).
 assert(bd:derives G(Le code L)).
 {eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply left_equality;[apply symmetry;exact val|exact yy]]. }
 pose(payment:=ArithmeticSortEndpointTyping.funding G M M L n D code mm mm(and_left _ _ _ pay)(and_right _ _ _ pay)nn dd bd).
 pose(out:=ArithmeticSortEndpointTyping.any_context G M M n D(Succ n)(xt D ann)code B payment wf old).
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ out)];eqs.
Qed.

Lemma product_exclusion G M n ar B c A V (mm:derives G(conditions M))(classifier:derives G(receipt M n ar B(srt c)))(shape:derives G(Eq B(pi A V))):derives G Bot.
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact classifier|];intros J g x h m op rd.
 pose proof(m _ shape)as bp;cbn[rename_formula]in bp;rewrite ArithmeticBinaryConstructors.binary_rename in bp.
 rewrite ArithmeticArgumentPruning.unary_rename in rd.
 eapply(ArithmeticCapturedBinderRows.project J(rename_parameters g M)false(rn g n)Zero(rn g ar)(rn g B)(rn g A)(rn g V)x h(srt(rn g c))Bot
 ltac:(lift m mm conditions_rename)bp(and_intro _ _ _ op rd)).
 intros K f raised a b dh dk U H more er bad;intros;rewrite ArithmeticArgumentPruning.unary_rename in bad.
 eapply ArithmeticTreeDeductions.unary_distinct;[|exact bad];discriminate.
Qed.

Theorem lambda G M n D ar ann t B ca av cb bv c A b (mm:derives G(conditions M))(cal:derives G(cert M n D ann t B ca av cb bv))
 (classifier:derives G(receipt M n ar B(srt c)))(shape:derives G(Eq t(lam A b))):derives G Bot.
Proof.
 pose(old:=and_right _ _ _ (and_right _ _ _ cal)).
 assert(tt0:derives G(ty M(Succ n)(xt D ann)(lam A b)B))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ old)];eqs).
 assert(nt:derives G(nf M(Succ n)(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ old)];eqs).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticFusedLambdaComponents.expose G M(Succ n)(xt D ann)A b B mm tt0 nt)].
 unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?H::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 5 G(normal_bound M)H);pose(g:=fun i=>5+i);pose(visible:=and_left _ _ _ (here C H))end.
 pose proof(m _ classifier)as rd;rewrite ArithmeticFusedResidentSortReturn.receipt_ren,ArithmeticArgumentPruning.unary_rename in rd.
 eapply(product_exclusion _ (rename_parameters g M)(rn g n)(rn g ar)(rn g B)(rn g c)(rn g A)(Var 4)ltac:(lift m mm conditions_rename)rd visible).
Qed.
Local Abbreviation var:=(unary TVar). Local Abbreviation readrow:=ArithmeticCapturedBinderRows.row.
Local Abbreviation num M a i:=(fact(syntax_table M)(Succ(syntax_bound M))Natural[a;i]).
Local Abbreviation get M D i B:=(fact(syntax_table M)(Succ(syntax_bound M))Lookup[D;i;B]).
Lemma older G M n D ar ann B i c (mm:derives G(conditions M))(wf:derives G(ArithmeticTypedSourceLeafPackets.wf M n D))
 (lookup:derives G(get M(xt D ann)(Succ i)B))(classifier:derives G(receipt M n ar B(srt c))):derives G(get M D i(srt c)).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact classifier|];intros J g z h m op rd.
 rewrite fact_rename;cbn[map];rewrite ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ lookup)as lk;rewrite fact_rename in lk;cbn[map]in lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 pose proof(m _ wf)as wf0;unfold ArithmeticTypedSourceLeafPackets.wf in wf0;rewrite ArithmeticNormalizedFacts.fact_rename in wf0.
 rewrite ArithmeticArgumentPruning.unary_rename in rd.
 exact(ArithmeticFusedSymbolicDeclarationRead.older J(rename_parameters g M)(rn g n)(rn g D)(rn g ann)(rn g ar)(rn g i)(rn g B)z h(srt(rn g c))ltac:(lift m mm conditions_rename)wf0 lk(and_intro _ _ _ op rd)).
Qed.

Theorem variable G M L n D ar ann t B ca av cb bv c x h y name (mm:derives G(conditions M))(pay:derives G(room M L))
 (nn:derives G(Le n L))(dd:derives G(Le D L))(yy:derives G(Le y L))(cc:derives G(Le(srt c)L))
 (cal:derives G(cert M n D ann t B ca av cb bv))(subject:derives G(readrow M n Zero ar t x h y))
 (classifier:derives G(receipt M n ar B(srt c)))(shape:derives G(Eq t(var name))):
 derives G(Or(num M name Zero)(ty M n D y(srt c))).
Proof.
 pose(old:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cal))).
 pose(wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)
 (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ cal))))).
 eapply(ArithmeticFusedSymbolicVariableSource.select G M n(xt D ann)Zero ar t name B x h y _ mm old subject shape).
 intros J g mode i b m fields;destruct mode.
 - apply false_elim;pose(impossible:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ fields)))).
   eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible J Zero)|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact impossible]].
 - cbn[rename_formula];apply or_left;rewrite fact_rename;exact(and_left _ _ _ fields).
 - cbn[rename_formula];apply or_right;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
   pose(M1:=rename_parameters g M). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
   pose proof(m _ wf)as wf0;rewrite ArithmeticNormalizedFacts.fact_rename in wf0.
   pose(rest:=and_right _ _ _ (and_right _ _ _ fields)).
   pose proof(and_left _ _ _ rest)as lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
   pose proof(m _ classifier)as rd;rewrite ArithmeticFusedResidentSortReturn.receipt_ren,ArithmeticArgumentPruning.unary_rename in rd.
   pose(saved:=older J M1(rn g n)(rn g D)(rn g ar)(rn g ann)(rn g B)i(rn g c)cfg wf0 lk rd).
   pose(tail:=and_right _ _ _ rest).
   pose proof(m _ cc)as cap;cbn[rename_formula]in cap;rewrite ArithmeticArgumentPruning.unary_rename in cap.
   exact(ArithmeticFusedPathDeclarationVariableChild.copy_at J M1 M1(rn g L)(rn g n)(rn g D)b i(srt(rn g c))(rn g y)cfg
    (ArithmeticGuardedReturnOccurrence.same_model _ _ cfg)ltac:(lift m pay ArithmeticFusedPathDeclarationVariableChild.budget_ren)
    (m _ nn)(m _ dd)cap(m _ yy)wf0(and_left _ _ _ tail)(ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ (and_right _ _ _ fields)))saved
    (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ tail)))).
Qed.
End ArithmeticFusedResidentBodyRules.
Print Assumptions ArithmeticFusedResidentBodyRules.sort.
Print Assumptions ArithmeticFusedResidentBodyRules.lambda.
Print Assumptions ArithmeticFusedResidentBodyRules.variable.
