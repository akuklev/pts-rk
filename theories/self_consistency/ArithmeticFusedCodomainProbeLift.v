(** The lift used beneath the retained binder is fixed by the original
    shift. Substituting in a closed product of sorts constructs its next
    shift and the literal sort substitution required by every probe step. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticHereditaryNormalSetup ArithmeticNumericConstructors ArithmeticScopeConstructors
 ArithmeticFusedZeroSelection ArithmeticFusedZeroBinderPrice ArithmeticSubstitutionNodeView ArithmeticOperationLeaves ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticModelCarrier
 ArithmeticProjectedRawInput ArithmeticShiftFunctionality ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticLocalAssignments
 ArithmeticSourceModelWitnesses ArithmeticClauseRenaming ArithmeticFormulaActions ArithmeticDiscreteOrder ArithmeticCallBounds.
Module ArithmeticFusedCodomainProbeLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation lit:=(unary TSort(nc 0)).
Local Abbreviation raw M op vs:=(fact(syntax_table M)(Succ(syntax_bound M))op vs). Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one). Local Abbreviation test:=(pi lit(pi lit lit)).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Opaque iterate.
Definition pair M y z:=And(raw M Shift[Zero;y;z])(raw M Substitute[two;z;lit;lit]).
Definition found M y:=BEx(syntax_bound M)(pair(rename_parameters S M)(shift_term y)(Var 0)).
Lemma pair_ren M y z f:rename_formula f(pair M y z)=pair(rename_parameters f M)(rn f y)(rn f z).
Proof. unfold pair;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma pair_sub M y z f:subst_formula f(pair M y z)=pair(subst_parameters f M)(subst_term f y)(subst_term f z).
Proof. unfold pair;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma found_ren M y f:rename_formula f(found M y)=found(rename_parameters f M)(rn f y).
Proof. unfold found,BEx;cbn[rename_formula];rewrite pair_ren,parameters_shift,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma pack G M y z (s:derives G(raw M Shift[Zero;y;z]))(h:derives G(raw M Substitute[two;z;lit;lit])):derives G(found M y).
Proof. eapply(ex_intro _ _ z);unfold inst;cbn[subst_formula];rewrite pair_sub,parameters_inst,!instantiate_shift_term.
 apply and_intro;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound G _ _ Shift [Zero;y;z] 2 s)|apply and_intro;assumption]. Qed.
Lemma second G M y x (mm:derives G(conditions M))(sub:derives G(raw M Substitute[one;y;pi lit lit;x])):derives G(found M y).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3(syntax_bound M));[|exact(ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.PiNode
 _ _ one y lit lit x(original_model _ _ mm)sub)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite found_ren.
 match goal with |-derives (?H::?K) _=>pose(f:=fun l=>3+l);pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(syntax_bound M)H);pose(data:=here K H)end.
 pose proof(m _ mm)as cfg;rewrite conditions_rename in cfg.
 pose(s:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
 pose(e:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ (original_model _ _ cfg)s).
 eapply(pack _ _ _ (Var 0));[field data|eapply ArithmeticFactTransport.transport;[|exact s]];repeat first[split|exact tt|apply eq_reflexivity|exact e].
Qed.
Lemma first G M y u x (mm:derives G(conditions M))(sh:derives G(raw M Shift[Zero;y;u]))
 (sub:derives G(raw M Substitute[Zero;y;test;x])):derives G(found M u).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3(syntax_bound M));[|exact(ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.PiNode
 _ _ Zero y lit(pi lit lit)x(original_model _ _ mm)sub)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite found_ren.
 match goal with |-derives (?H::?K) _=>pose(f:=fun l=>3+l);pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(syntax_bound M)H);pose(data:=here K H)end.
 pose proof(m _ mm)as cfg;rewrite conditions_rename in cfg. pose proof(m _ sh)as shifted;rewrite fact_rename in shifted.
 pose(e:=ArithmeticShiftFunctionality.shift_unique _ _ _ Zero(rn f y)(Var 0)(rn f u)(original_model _ _ cfg)ltac:(field data)shifted).
 eapply(second _ _ _ (Var 1)cfg);eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data)))];
 repeat first[split|exact tt|apply eq_reflexivity|exact e].
Qed.

Definition cost n:=sum[test;invoke Scope[Succ n;test];invoke Scope[Succ n;lit];invoke Scope[Succ(Succ n);pi lit lit];
 invoke Scope[Succ(Succ n);lit];invoke Scope[Succ(Succ(Succ n));lit]].
Lemma cost_sub n f:subst_term f(cost n)=cost(subst_term f n).
Proof. unfold cost,sum;cbn[fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Theorem prepare G M v n y u (mm:derives G(conditions M))(bs:derives G(Le(iterate 384 v)(syntax_bound M)))
 (nn:derives G(Le n v))(yy:derives G(Le y v))(sc:ArithmeticProjectedRawInput.scoped G n y)(sh:derives G(raw M Shift[Zero;y;u])):derives G(found M u).
Proof.
 pose(w:=iterate 128 v). pose(h:=ArithmeticFusedZeroBinderPrice.one cost _ cost_sub eq_refl G n v nn).
 assert(cb:derives G(Le(cost n)w))by(eapply transitive;[exact h|apply height_monotone;vm_compute;lia]).
 assert(large:derives G(Le(iterate 153 w)(syntax_bound M)))by(unfold w;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 384);lia|exact bs]).
 pose(b:=transitive _ _ _ _ cb(transitive _ _ _ _ (increasing 153 G w)large)).
 pose(rm:=original_model _ _ mm). pose(n0:=ArithmeticNumericConstructors.zero _ _ _ rm(and_left _ _ _ (capacities _ _ mm))).
 assert(scope0:ArithmeticProjectedRawInput.scoped G(Succ n)test).
 { exists(syntax_bound M),(syntax_table M);split;[exact rm|].
   repeat first[solve[eapply transitive;[|exact b];unfold cost;ArithmeticFusedZeroSelection.pick]|
     eapply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.PiNode);[exact rm| | |]|
     eapply(ArithmeticScopeConstructors.leaf _ false);[exact rm|exact n0|apply eq_reflexivity|]]. }
 eapply(ArithmeticProjectedRawInput.observe G w n Zero y test _ sc scope0(zero _ _)(transitive _ _ _ _ nn(increasing 128 G v))(transitive _ _ _ _ yy(increasing 128 G v))).
 - eapply transitive;[|exact cb];unfold cost;ArithmeticFusedZeroSelection.pick.
 - intros J f x m [R mr sub _ _];rewrite found_ren.
   pose proof(m _ sh)as shift0;rewrite fact_rename in shift0.
   pose proof(m _ mm)as cfg;rewrite conditions_rename in cfg.
   pose proof(m _ large)as cap;cbn[rename_formula]in cap;rewrite iterate_rename in cap.
   eapply(first J (rename_parameters f M)(rn f y)(rn f u)x cfg shift0).
   eapply ArithmeticModelCarrier.original_fact;[exact cap|exact mr|exact(original_model _ _ cfg)|exact sub].
Qed.
End ArithmeticFusedCodomainProbeLift.
Print Assumptions ArithmeticFusedCodomainProbeLift.prepare.
