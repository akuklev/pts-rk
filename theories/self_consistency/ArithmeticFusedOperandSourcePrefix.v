(** The original well-formed context provides each retained source declaration,
    including under binders introduced while checking a hidden classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticTermTowerBounds
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticTypedSourceLeafPackets ArithmeticTypedOffsetPrefix
 ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicOffsetDeclaration ArithmeticFusedSymbolicFreshLookup ArithmeticFusedPathDeclarationSelected
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses
 ArithmeticAuxiliaryTypingConstructors ArithmeticBinaryConstructors ArithmeticOffsetSubstitutionSetup ArithmeticFixedOriginInterpretation.
Module ArithmeticFusedOperandSourcePrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation dep:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Opaque iterate.
Definition held Q F n0 D n k C:=Imp(wf Q(Succ n)C)(pre F n0 D(Succ k)C).
Lemma held_ren Q F n0 D n k C f:rename_formula f(held Q F n0 D n k C)=held(rename_parameters f Q)(Oren f F)(rn f n0)(rn f D)(rn f n)(rn f k)(rn f C).
Proof. unfold held,wf,ArithmeticNormalizedFacts.fact;cbn[rename_formula];rewrite fact_rename,ArithmeticTypedOffsetPrefix.state_rename;reflexivity. Qed.
Lemma held_sub Q F n0 D n k C f:subst_formula f(held Q F n0 D n k C)=held(subst_parameters f Q)(ArithmeticTypingOffsetParameters.subst_parameters f F)
 (subst_term f n0)(subst_term f D)(subst_term f n)(subst_term f k)(subst_term f C).
Proof. unfold held,wf,ArithmeticNormalizedFacts.fact;cbn[subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticTypedOffsetPrefix.state_subst;reflexivity. Qed.
Lemma held_bounded Q F n0 D n k C:bounded(held Q F n0 D n k C).
Proof. apply bounded_imp;[apply fact_bounded|apply ArithmeticTypedOffsetPrefix.state_bounded]. Qed.

Theorem extend G Q F T A budget r n k C a (rd:derives G(cfg Q F T A budget r))(age:derives G(dep(r 0)k n))
 (old:derives G(held Q F(r 0)(r 1)n k C)):derives G(held Q F(r 0)(r 1)(Succ n)(Succ k)(xt C a)).
Proof.
 apply imp_intro.
 match goal with |-derives (?H::?J) _=>pose(B:=H::J);pose(child:=here J H);pose(m:=fun Y (h:derives G Y)=>under _ H _ h) end.
 pose(c0:=m _ rd). pose(parent:=m _ old). pose(a0:=m _ age).
 pose(fields:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field B (normal_bound Q)(normal_table Q) ArithmeticNormalizedProgram.Wf[Succ(Succ n);xt C a]).
 pose proof(ArithmeticFusedPathDeclarationSourcePrefix.room _ _ _ _ _ _ _ _ c0(fields 1 child))as size.
 change (derives B(Le(xt C a)(ArithmeticFixedOriginInterpretation.seed F))) in size.
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ c0))).
 assert(kn:derives B (Le k budget)).
 {eapply transitive;[exact(ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ a0)|eapply transitive;[do 2 apply ArithmeticCallBounds.forget_successor;exact(fields 0 child)|field c0]]. }
 pose proof(expression_bound (Succ(Succ(Var 0))) _ (fun _=>k)budget ltac:(intros;exact kn))as bound.
 assert(limit:derives B (Le(Succ(Succ k))(ArithmeticOffsetSubstitutionSetup.source_bound(ArithmeticTypingOffsetParameters.substitutions F)))).
 {eapply transitive;[exact bound|eapply transitive;[apply(height_monotone _ 390);cbn;lia|eapply transitive;[field alloc|exact(ArithmeticTypingOffsetModels.source_input_bound _ _ (and_left _ _ _ alloc))]]]. }
 pose(age1:=ArithmeticFusedSymbolicVariableDepth.lift _ _ _ _ _ _ a0(eq_reflexivity _ _)(eq_reflexivity _ _)).
 eapply(ArithmeticFusedSymbolicOffsetDeclaration.open0 _ Q(Succ n)C a _ (and_left _ _ _ c0)child).
 intros J f c cv more wf0 typ num0;rewrite ArithmeticTypedOffsetPrefix.state_rename;cbn[rename_term];rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ c0)as cc;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in cc.
 pose(i:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ cc).
 pose proof(more _ parent)as prev;rewrite held_ren in prev.
 pose proof(more _ size)as sz;cbn[rename_formula]in sz;rewrite ArithmeticBinaryConstructors.binary_rename in sz.
 eapply(ArithmeticFusedPathDeclarationSourcePrefix.extend J(rename_parameters f Q)(Oren f F)(rn f T)(rn f A)(rn f budget)(rr f r)
 (Succ(rn f k))(Succ(rn f n))(rn f C)(rn f a)c cv).
 - exact cc.
 - exact(more _ age1).
 - exact(more _ limit).
 - exact sz.
 - exact(imp_elim _ _ _ prev wf0).
 - apply and_intro;[exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ i(and_left _ _ _ typ))|
   exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ i(and_right _ _ _ typ))].
 - exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ i num0).
Qed.
End ArithmeticFusedOperandSourcePrefix.
Print Assumptions ArithmeticFusedOperandSourcePrefix.extend.
