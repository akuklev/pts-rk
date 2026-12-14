(** A weak step in the operator of a substituted normal application comes
    from an original application. Recover its two strictly earlier children
    in the source checker and its actual component substitutions in the read
    checker, even when the replacement and the source have other observers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedHeadCases ArithmeticTypedSourcePackets
 ArithmeticNormalizedInversion ArithmeticNormalWeakExclusion ArithmeticTypedSourceTransfer ArithmeticDevelopedReadbackAgreement ArithmeticRankedSubstitutionVariable
 ArithmeticTreeCodes ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticSubstitutionNodeView ArithmeticOperationLeaves ArithmeticScopeConstructors
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedComponentApplicationClock ArithmeticTypingRowDescent ArithmeticCapturedWeakApplication
 ArithmeticCapturedBetaEndpoint ArithmeticFusedOperandBranches ArithmeticCallBounds ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedOperandScene
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedCompactVariableOrigin.
Module ArithmeticFusedStampedLeftSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation weak K n t h v:=(ArithmeticNormalizedFacts.fact(normal_table K)(Succ(normal_bound K))ArithmeticNormalizedProgram.WeakTarget[n;t;h;v]).
Local Abbreviation raw K k u t x:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;x]).
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation app:=(binary TApp).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma normal_stops G K M n u h y (mk:derives G(conditions K))(mm:derives G(conditions M))(hn:derives G(nf M n u))(step:derives G(weak K n u h y)):derives G Bot.
Proof.
 eapply(ArithmeticDevelopedReadbackAgreement.together G K M Zero Bot mk mm);intros J e P m mp ik im _.
 eapply(ArithmeticNormalWeakExclusion.normal_no_weak J true _ _ _ _ (rn e n)(rn e u)(rn e h)(rn e y)(normal_model _ _ mp)).
 - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact im|lift m hn ArithmeticHereditaryNormalSyntax.normal_rename].
 - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact ik|lift m step ArithmeticNormalizedFacts.fact_rename].
Qed.

Lemma rigid G K n t h y tag v (empty:ArithmeticNormalizedInversion.weak_cases tag=[])(mk:derives G(conditions K))
 (shape:derives G(Eq t(unary tag v)))(step:derives G(weak K n t h y)):derives G Bot.
Proof.
 assert(row:derives G(weak K n(unary tag v)h y))by(eapply ArithmeticFactTransport.transport;[|exact step];eqs).
 pose proof(ArithmeticNormalizedInversion.weak_invert G tag _ _ _ _ _ _ _ _ _ (normal_model G K mk)row)as bad;rewrite empty in bad;exact bad.
Qed.

Lemma binder G K kind n k u a b x w y (empty:ArithmeticNormalizedInversion.weak_cases(ArithmeticBinaryConstructors.tag kind)=[])
 (mk:derives G(conditions K))(sr:derives G(raw K k u(binary(ArithmeticBinaryConstructors.tag kind)a b)x))(step:derives G(weak K n x w y)):derives G Bot.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticSubstitutionNodeView.node_view G kind _ _ k u a b x(original_model _ _ mk)sr)].
 unfold ArithmeticQuantifierBlocks.raise;pose(e:=fun j=>3+j).
 match goal with |-derives (?H::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(syntax_bound K)H);pose(data0:=here C H)end.
 eapply(rigid _ (rename_parameters e K)(rn e n)(rn e x)(rn e w)(rn e y)(ArithmeticBinaryConstructors.tag kind)(ArithmeticTreeCodes.pair_term(Var 2)(Var 1))empty);
 [lift m mk conditions_rename|exact(and_left _ _ _ data0)|lift m step ArithmeticNormalizedFacts.fact_rename].
Qed.

Lemma original G Q K M n C k u t T x w y Z (mq:derives G(conditions Q))(mk:derives G(conditions K))(mm:derives G(conditions M))
 (normal:derives G(nf M n u))(orig:derives G(ty Q(Succ n)C t T))(raw0:derives G(raw K k u t x))(step:derives G(weak K n x w y))
 (go:forall J e f a,mv G J e->derives J(Eq(rn e t)(app f a))->derives J(rename_formula e Z)):derives G Z.
Proof.
 eapply(ArithmeticTypedHeadCases.cases G Q(Succ n)C t T Z mq orig).
 - intros J e flag c m shape;apply false_elim.
   pose(P:=rename_parameters e K). pose(modelP:=ltac:(lift m mk conditions_rename):derives J(conditions P)).
   assert(sr:derives J(raw P(rn e k)(rn e u)(unary(ArithmeticScopeConstructors.leaf_tag flag)c)(rn e x))).
   { eapply ArithmeticFactTransport.transport;[|lift m raw0 fact_rename];eqs. }
   pose proof(m _ step)as sw;rewrite ArithmeticNormalizedFacts.fact_rename in sw.
   destruct flag.
   + eapply(ArithmeticRankedSubstitutionVariable.view J _ _ (rn e k)(rn e u)c(rn e x)Bot(original_model _ _ modelP)sr).
     * intros H g name more eq;exact(rigid H(rename_parameters g P)(rn g(rn e n))(rn g(rn e x))(rn g(rn e w))(rn g(rn e y))TVar name eq_refl
         ltac:(lift more modelP conditions_rename)eq ltac:(lift more sw ArithmeticNormalizedFacts.fact_rename)).
     * intros H g more _ hit;pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
       rewrite !rename_term_comp in hit;pose(back:=symmetry _ _ _ hit).
       eapply(normal_stops H(rename_parameters(fun i=>g(e i))K)(rename_parameters(fun i=>g(e i))M)(rn (fun i=>g(e i))n)
        (rn(fun i=>g(e i))u)(rn(fun i=>g(e i))w)(rn(fun i=>g(e i))y));[lift both mk conditions_rename|lift both mm conditions_rename|
        lift both normal ArithmeticHereditaryNormalSyntax.normal_rename|].
       eapply ArithmeticFactTransport.transport;[|lift both step ArithmeticNormalizedFacts.fact_rename];eqs.
   + exact(rigid J P(rn e n)(rn e x)(rn e w)(rn e y)TSort c eq_refl modelP
       (ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ (original_model _ _ modelP)sr)sw).
 - intros J e kind f a m shape;destruct kind;[| |exact(go J e f a m shape)].
   all:apply false_elim.
   1:eapply(binder J(rename_parameters e K) ArithmeticBinaryConstructors.PiNode (rn e n)(rn e k)(rn e u)f a(rn e x)(rn e w)(rn e y)).
   5:eapply(binder J(rename_parameters e K) ArithmeticBinaryConstructors.LamNode (rn e n)(rn e k)(rn e u)f a(rn e x)(rn e w)(rn e y)).
   all:first
   [reflexivity|solve[lift m mk conditions_rename]|solve[eapply ArithmeticFactTransport.transport;[|lift m raw0 fact_rename];eqs]|lift m step ArithmeticNormalizedFacts.fact_rename].
Qed.

End ArithmeticFusedStampedLeftSpine.
Print Assumptions ArithmeticFusedStampedLeftSpine.original.
