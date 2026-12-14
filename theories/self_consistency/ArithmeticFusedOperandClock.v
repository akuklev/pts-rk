(** A strict predecessor already contains a least relation for its own
    pool. Inverting a lambda inside that relation keeps the original
    clock for its annotation, normalized domain, body and codomain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypingRowDescent ArithmeticLeastRowDescent ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticFiniteRowPool
 ArithmeticGuardedPlateauChildren ArithmeticGuardedPlateauSource ArithmeticGuardedPlateauDescent ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticFusedSymbolicRecursiveTyping ArithmeticFusedZeroHead ArithmeticDevelopedNormalDigit ArithmeticRelativeHornCases ArithmeticRelativeArgumentPruning ArithmeticTypingInversion
 ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticBoundedBlockMapping ArithmeticClauseFormula.
Module ArithmeticFusedOperandClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation pool:=ArithmeticTypingRowDescent.pool_limit.
Local Abbreviation line:=ArithmeticTypingRowDescent.result. Local Abbreviation code:=ArithmeticGuardedPlateauSource.code.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence. Local Abbreviation lam:=(binary TLam).
Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Theorem instance G Q j x (fit:derives G(Le(Succ x)(low Q)))(old:derives G(line false Q j x)):
 derives G(line true Q j x).
Proof.
 eapply ArithmeticTypingRowDescent.use_point;[exact old|];intros J f m table L ht hl h;rewrite ArithmeticTypingRowDescent.result_ren.
 pose(P:=rename_parameters f Q). pose(st:=and_left _ _ _ h).
 eapply ArithmeticTypingRowDescent.introduce_point;[exact ht|exact hl|apply and_intro;[exact st|]].
 eapply and_right;exact(ArithmeticLeastRowDescent.invert J(ArithmeticTypingRowDescent.operator P)(ArithmeticTypingRowDescent.labels table(low P)(rn f j))
 L(low P)(rn f x)(ArithmeticRelativeHornSyntax.operator_bounded _ _ _ _)(ArithmeticFiniteRowPool.listed_bounded _ _ _ _)(and_right _ _ _ st)(m _ fit)(and_right _ _ _ h)).
Qed.

Lemma lambda_rule G Q j n D a t T (fit:derives G(Le(Succ(code n D a t T))(low Q)))(old:derives G(line false Q j(code n D a t T))):
 derives G(ArithmeticGuardedPlateauSource.common Q j n D a t T).
Proof.
 pose(local0:=instance _ _ _ _ fit old).
 unfold ArithmeticGuardedPlateauSource.common;eapply(ArithmeticBoundedBlockMapping.map_block 2(pool Q));[|exact local0].
 apply and_intro;[eapply and_left;apply here|]. unfold ArithmeticGuardedPlateauSource.rule.
 eapply ArithmeticRelativeArgumentPruning.prune;[exact(ArithmeticTypingInversion.typing_plan TLam)|reflexivity|].
 eapply ArithmeticRelativeHornCases.prune;[apply ArithmeticNormalizedFacts.selection|].
 match goal with |-derives (?H::?K) _=>pose proof(and_right _ _ _ (here K H))as chosen end.
 unfold ArithmeticClauseFormula.up in chosen;rewrite ArithmeticGuardedPlateauSource.code_ren in chosen;exact chosen.
Qed.

Lemma at_rule G Q N j n D a t T Z (mq:derives G(conditions Q))(mn:derives G(conditions N))(norm:derives G(nf N n(lam a t)))(chosen:derives G(ArithmeticGuardedPlateauSource.common Q j n D a t T))
 (use:forall J f A B c d,mv G J f->derives J(Eq(rn f a)A)->derives J(Eq(rn f T)(pi A B))->
 derives J(occ(rename_parameters f Q)(rn f j)(rn f n)(rn f D)A(srt c))->
 derives J(occ(rename_parameters f Q)(rn f j)(Succ(rn f n))(xt(rn f D)A)B(srt d))->
 derives J(obs(rename_parameters f Q)(rename_parameters f N)(rn f j)(Succ(rn f n))(xt(rn f D)A)(rn f t)B)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(kids:=ArithmeticFusedZeroHead.children G N ArithmeticBinaryConstructors.LamNode n a t mn norm).
 eapply ArithmeticGuardedPlateauChildren.open0;[exact chosen|].
 intros J f m tab L A B c d script rec. pose(P:=rename_parameters f Q). pose(S0:=rename_parameters f N).
 pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions P)). pose(mc:=ltac:(lift m mn conditions_rename):derives J(conditions S0)).
 pose(state:=ArithmeticGuardedPlateauChildren.clock rec). pose(ht:=ArithmeticGuardedPlateauChildren.table_room rec). pose(hl:=ArithmeticGuardedPlateauChildren.last_room rec).
 pose(dom:=ArithmeticGuardedPlateauChildren.domain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rec).
 pose(rd:=ArithmeticFusedSymbolicRecursiveTyping.original _ _ _ _ _ _ _ cfg state(ArithmeticGuardedPlateauChildren.read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rec)).
 assert(na0:derives G(nf N n a))by(exact(and_left _ _ _ kids)).
 assert(nb0:derives G(nf N(Succ n)t))by(exact(and_right _ _ _ kids)).
 pose(na:=ltac:(lift m na0 ArithmeticHereditaryNormalSyntax.normal_rename):derives J(nf S0(rn f n)(rn f a))).
 pose(nb:=ltac:(lift m nb0 ArithmeticHereditaryNormalSyntax.normal_rename):derives J(nf S0(Succ(rn f n))(rn f t))).
 pose(equal:=ArithmeticDevelopedNormalDigit.identity J S0 P(rn f n)(rn f a)script A mc cfg na rd).
 eapply(use J f A B c d m);[exact equal|apply symmetry;exact(ArithmeticGuardedPlateauChildren.classification _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rec)| | |].
 - exact(ArithmeticFusedPathDeclarationApplicationSource.mark _ _ _ _ _ _ _ _ _ cfg state ht hl dom).
 - exact(ArithmeticFusedPathDeclarationApplicationSource.mark _ _ _ _ _ _ _ _ _ cfg state ht hl(ArithmeticGuardedPlateauChildren.classifier rec)).
 - eapply ArithmeticFusedPathDeclarationApplicationSource.together;[exact(ArithmeticFusedPathDeclarationApplicationSource.mark _ _ _ _ _ _ _ _ _ cfg state ht hl(ArithmeticGuardedPlateauChildren.body rec))|exact nb].
Qed.

Theorem children G Q N j n D a t T Z (mq:derives G(conditions Q))(mn:derives G(conditions N))(old:derives G(obs Q N j n D(lam a t)T))
 (use:forall J f A B c d,mv G J f->derives J(Eq(rn f a)A)->derives J(Eq(rn f T)(pi A B))->
 derives J(occ(rename_parameters f Q)(rn f j)(rn f n)(rn f D)A(srt c))->
 derives J(occ(rename_parameters f Q)(rn f j)(Succ(rn f n))(xt(rn f D)A)B(srt d))->
 derives J(obs(rename_parameters f Q)(rename_parameters f N)(rn f j)(Succ(rn f n))(xt(rn f D)A)(rn f t)B)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(at_rule G Q N j n D a t T Z mq mn (and_right _ _ _ (and_left _ _ _ old)));[|exact use].
 exact(lambda_rule G Q j n D a t T(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ old)))(and_right _ _ _ old)).
Qed.
End ArithmeticFusedOperandClock.
Print Assumptions ArithmeticFusedOperandClock.instance.
Print Assumptions ArithmeticFusedOperandClock.children.
