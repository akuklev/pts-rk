(** Remove an arbitrary binder with sort zero. A variable stays a
    variable or becomes that closed sort. The old leaf certificate pays
    for either output at every cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticReadbackConstructors
 ArithmeticSubstitutionVariableCases ArithmeticClauseArguments ArithmeticHornCases ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticConstructorInversion ArithmeticSourceModelWitnesses ArithmeticOperationLeaves ArithmeticSubstitutionFunctionality ArithmeticCallCongruence
 ArithmeticFactTransport ArithmeticFusedResidentScriptBounds ArithmeticArgumentPruning ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
Module ArithmeticFusedResidentLoweredLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases ArithmeticClauseFormula.ArithmeticClauseFormula EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation filler:=(unary TSort(nc 0)).
Local Abbreviation tag:=ArithmeticReadbackConstructors.leaf_tag. Local Abbreviation leaf b t:=(unary(tag b)t).
Local Abbreviation subst0 W R k a x:=(fact R(Succ W)Substitute[k;filler;a;x]). Local Abbreviation var:=(unary TVar).
Local Abbreviation out0:=ArithmeticFusedResidentScriptBounds.receipt. Local Abbreviation room:=ArithmeticFusedResidentScriptBounds.room.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition shape G flag x Z:=forall J g b name,mv G J g->derives J(Eq(rn g x)(leaf b name))->derives J(Le(atom(tag b))(atom(tag flag)))->derives J(rename_formula g Z).
Lemma variable_branch G q W R k a x Z (go:shape G true x Z):
 ArithmeticHornCases.branch(clause q)G W R(Succ W)(invoke Substitute[k;filler;var a;x])Z.
Proof.
 unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise.
 pose(len:=local_count(clause q)). pose(g:=fun i=>len+i).
 match goal with |-derives (?F::?C) _=>pose(J:=F::C);pose(m:=ArithmeticSourceModelWitnesses.under_block len G W F);pose(mx:=here C F)end.
 pose(eq0:=output_equation J q R(Succ W)k filler a x mx).
 destruct q.
 - exact(go J g true(Var 2)m(symmetry _ _ _ eq0)(reflexive _ _)).
 - pose(arg:=ArithmeticClauseArguments.argument J subst_selected R(Succ W) Substitute[Var 0;Var 1;var(Var 2);Var 1][k;filler;var a;x]1 eq_refl mx).
   exact(go J g false(nc 0)m(transitivity _ _ _ _ (symmetry _ _ _ eq0)arg)(ArithmeticFusedResidentScriptBounds.changed_leaf J)).
 - exact(go J g true(Var 3)m(symmetry _ _ _ eq0)(reflexive _ _)).
Qed.
Lemma term_id t:rn (fun i=>i)t=t. Proof. induction t;cbn;congruence. Qed.
Lemma observe G W R (flag:bool) k a x Z (mr:derives G(model W R(Succ W)))(sub:derives G(subst0 W R k(leaf flag a)x))(go:shape G flag x Z):derives G Z.
Proof.
 destruct flag.
 - eapply ArithmeticHornCases.run;[|exact(ArithmeticConstructorInversion.substitution_invert G TVar W R(Succ W)k filler a x mr sub)].
   split;[exact(variable_branch G Below W R k a x Z go)|split;[exact(variable_branch G Selected W R k a x Z go)|split;[exact(variable_branch G Above W R k a x Z go)|exact tt]]].
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z). eapply(go G (fun i=>i) false a);[intros A d;rewrite ArithmeticInductionSyntax.rename_identity;exact d|rewrite term_id;exact(ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ mr sub)|apply reflexive].
Qed.
Lemma named G M n b a x y d (mm:derives G(conditions M))(sx:derives G(Eq x(leaf b a)))(sy:derives G(Eq x y))
 (sc:derives G(fact(syntax_table M)(Succ(syntax_bound M))Scope[n;x]))(bd:derives G(Le(atom(tag b))d))(cap:derives G(room false M n x d y)):derives G(out0 false M n x d y).
Proof.
 pose(t:=leaf b a). pose(yt:=transitivity _ _ _ _ (symmetry _ _ _ sy)sx).
 assert(scope:derives G(fact(syntax_table M)(Succ(syntax_bound M))Scope[n;t]))by(eapply ArithmeticFactTransport.transport;[|exact sc];eqs).
 assert(pay:derives G(room false M n t d t)).
 {unfold room; eapply left_equality;[|exact cap];apply ArithmeticFactTransport.call_equal;eqs. }
 pose(observed:=ArithmeticReadbackConstructors.leaf G b _ _ _ _ n a(normal_model _ _ mm)scope(ArithmeticFusedResidentScriptBounds.cheaper _ _ _ _ _ _ _ _ bd pay)).
 pose(tx:=symmetry _ _ _ sx). pose(ty:=symmetry _ _ _ yt).
 eapply(ArithmeticFusedResidentScriptBounds.give G false M n x d y(atom(tag b))bd);eapply ArithmeticFactTransport.transport;[|exact observed];eqs.
Qed.
Theorem at_leaf G M W R flag n k a x y (mm:derives G(conditions M))(mr:derives G(model W R(Succ W)))
 (first:derives G(subst0 W R k(leaf flag a)x))(last:derives G(subst0 W R k(leaf flag a)y))(sc:derives G(fact(syntax_table M)(Succ(syntax_bound M))Scope[n;x]))
 (cap:derives G(room false M n x(atom(tag flag))y)):derives G(out0 false M n x(atom(tag flag))y).
Proof.
 pose(same:=ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _ mr first last).
 eapply(observe G W R flag k a x _ mr first);intros J g b name m sh bd;rewrite ArithmeticFusedResidentScriptBounds.receipt_ren.
 assert(tag_ren:rn g(atom(tag flag))=atom(tag flag))by(destruct flag;reflexivity). rewrite tag_ren.
 pose proof(m _ cap)as h;rewrite ArithmeticFusedResidentScriptBounds.room_ren,tag_ren in h.
 exact(named J(rename_parameters g M)(rn g n)b name(rn g x)(rn g y)(atom(tag flag))ltac:(lift m mm conditions_rename)sh(m _ same)ltac:(lift m sc fact_rename)bd h).
Qed.
End ArithmeticFusedResidentLoweredLeaves.
Print Assumptions ArithmeticFusedResidentLoweredLeaves.at_leaf.
