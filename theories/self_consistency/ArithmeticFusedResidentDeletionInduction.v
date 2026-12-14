(** Bounded object-language induction on the physical read certificate.
    The same row covers all binder cutoffs, both read modes, and every
    pair of outputs of the original substitution table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticFusedResidentScriptBounds ArithmeticReadbackFunctionSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint
 ArithmeticFormulaActions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticClauseRenaming ArithmeticDomainSyntax.
Module ArithmeticFusedResidentDeletionInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation filler:=(unary TSort(nc 0)). Local Abbreviation sub W R k t x:=(fact R(Succ W)Substitute[k;filler;t;x]).
Local Abbreviation read:=ArithmeticFusedResidentScriptBounds.read. Local Abbreviation receipt:=ArithmeticFusedResidentScriptBounds.receipt.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation allb:=ArithmeticBoundedQuantifierBlocks.alls.
Local Abbreviation before:=ArithmeticInductionSyntax.before.
Definition input b P W R d n t H k x y:=And(read b P(Succ n)t d H)(And(Le k n)(And(sub W R k t x)(sub W R k H y))).
Definition test b P M W R d n t H k x y:=Imp(input b P W R d n t H k x y)(receipt b M n x d y).
Definition one b P M W R d:=allb 6(Add W(normal_bound P))
 (test b(up_parameters 6 P)(up_parameters 6 M)(up 6 W)(up 6 R)(up 6 d)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition joint P M W R d:=And(one true P M W R d)(one false P M W R d).
Definition property P M W R:=joint(rename_parameters S P)(rename_parameters S M)(shift_term W)(shift_term R)(Var 0).
Lemma input_ren b P W R d n t H k x y f:rename_formula f(input b P W R d n t H k x y)=
 input b(rename_parameters f P)(rn f W)(rn f R)(rn f d)(rn f n)(rn f t)(rn f H)(rn f k)(rn f x)(rn f y).
Proof. unfold input;cbn[rename_formula];rewrite ArithmeticFusedResidentScriptBounds.read_ren,!fact_rename;reflexivity. Qed.
Lemma input_sub b P W R d n t H k x y f:subst_formula f(input b P W R d n t H k x y)=
 input b(subst_parameters f P)(st f W)(st f R)(st f d)(st f n)(st f t)(st f H)(st f k)(st f x)(st f y).
Proof. unfold input;cbn[subst_formula];rewrite ArithmeticFusedResidentScriptBounds.read_sub,!fact_subst;reflexivity. Qed.
Lemma res_sub b M n x d y f:subst_formula f(receipt b M n x d y)=receipt b(subst_parameters f M)(st f n)(st f x)(st f d)(st f y).
Proof. unfold receipt;rewrite ArithmeticGroundHornSyntax.block_subst,ArithmeticFusedResidentScriptBounds.read_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma test_sub b P M W R d n t H k x y f:subst_formula f(test b P M W R d n t H k x y)=
 test b(subst_parameters f P)(subst_parameters f M)(st f W)(st f R)(st f d)(st f n)(st f t)(st f H)(st f k)(st f x)(st f y).
Proof. unfold test;cbn[subst_formula];rewrite input_sub,res_sub;reflexivity. Qed.
Lemma test_ren b P M W R d n t H k x y f:rename_formula f(test b P M W R d n t H k x y)=
 test b(rename_parameters f P)(rename_parameters f M)(rn f W)(rn f R)(rn f d)(rn f n)(rn f t)(rn f H)(rn f k)(rn f x)(rn f y).
Proof. unfold test;cbn[rename_formula];rewrite input_ren,ArithmeticFusedResidentScriptBounds.receipt_ren;reflexivity. Qed.
Lemma one_sub b P M W R d f:subst_formula f(one b P M W R d)=one b(subst_parameters f P)(subst_parameters f M)(st f W)(st f R)(st f d).
Proof. unfold one;rewrite ArithmeticUniversalBlocks.block_subst,test_sub,!up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma one_ren b P M W R d g:rename_formula g(one b P M W R d)=one b(rename_parameters g P)(rename_parameters g M)(rn g W)(rn g R)(rn g d).
Proof. unfold one;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,test_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma joint_ren P M W R d f:rename_formula f(joint P M W R d)=joint(rename_parameters f P)(rename_parameters f M)(rn f W)(rn f R)(rn f d).
Proof. unfold joint;cbn[rename_formula];rewrite !one_ren;reflexivity. Qed.
Lemma inst_row P M W R d:inst d(property P M W R)=joint P M W R d.
Proof. unfold inst,property,joint;cbn[subst_formula];rewrite !one_sub,!parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren P M W R g:rename_formula(lift_rename g)(property P M W R)=property(rename_parameters g P)(rename_parameters g M)(rn g W)(rn g R).
Proof. unfold property;rewrite joint_ren,!ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma bounded_row P M W R:bounded(property P M W R).
Proof. unfold property,joint,one,test,input;repeat first[solve[apply fact_bounded]|solve[apply ArithmeticFusedResidentScriptBounds.receipt_bounded]|apply ArithmeticBoundedQuantifierBlocks.alls_bounded|apply bounded_and|apply bounded_imp|apply bounded_le]. Qed.
Definition conclusion G b P M W R d:=forall J f n t H k x y,mv G J f->
 derives J(input b(rename_parameters f P)(rn f W)(rn f R)(rn f d)n t H k x y)->derives J(receipt b(rename_parameters f M)n x(rn f d)y).
Lemma introduce G b P M W R d (go:conclusion G b P M W R d):derives G(one b P M W R d).
Proof. unfold one,test;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply(go _ (fun i=>6+i));[intros A h;apply under,ArithmeticBoundedQuantifierBlocks.push;exact h|apply here]. Qed.
Lemma apply_at G b P M W R d n t H k x y (all0:derives G(joint P M W R d))(in0:derives G(input b P W R d n t H k x y)):derives G(receipt b M n x d y).
Proof.
 assert(row0:derives G(one b P M W R d))by(destruct b;[exact(and_left _ _ _ all0)|exact(and_right _ _ _ all0)]).
 pose(s:=fun i=>nth i[y;x;k;H;t;n]Zero).
 pose(first:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ in0))). pose(last:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ in0))).
 pose(l:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G R(Succ W)Substitute[k;filler;t;x]i first)).
 pose(r:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G R(Succ W)Substitute[k;filler;H;y]i last)).
 pose(dep:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G(normal_table P)(Succ(normal_bound P))(ArithmeticNormalizedProgram.slot(ArithmeticReadbackFunctionSyntax.op b))[Succ n;t;d;H]0(and_left _ _ _ in0))).
 assert(bound:forall i,i<6->derives G(Le(s i)(Add W(normal_bound P)))).
 {intros [|[|[|[|[|[|i]]]]]] hi;try lia;cbn[s nth].
  all:try solve[eapply transitive with(t:=W);[first[exact(r 3)|exact(l 3)|exact(l 0)|exact(r 2)|exact(l 2)]|apply ArithmeticAdditionCancellation.extend_right]].
  eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact dep|apply ArithmeticDigitBounds.extend_left]. }
 pose proof(ArithmeticUniversalBlocks.assigned 6 G _ _ s bound row0)as hit.
 rewrite test_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up in hit.
 exact(imp_elim _ _ _ hit in0).
Qed.
Definition prior G b P M W R d n t H k x y e (ih:derives G(before(property P M W R)e))(lt0:derives G(Le(Succ d)e))
 (in0:derives G(input b P W R d n t H k x y)):derives G(receipt b M n x d y).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ ih lt0)as h;rewrite inst_row in h;exact(apply_at _ _ _ _ _ _ _ _ _ _ _ _ _ h in0). Qed.
Theorem induction G P M W R (step:forall J g e,mv G J g->
 derives J(before(property(rename_parameters g P)(rename_parameters g M)(rn g W)(rn g R))e)->
 derives J(joint(rename_parameters g P)(rename_parameters g M)(rn g W)(rn g R)e)):derives G(All(property P M W R)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply bounded_row|apply all_intro,imp_intro].
 eapply(step _ S(Var 0));[intros A h;apply under,renaming;exact h|].
 rewrite <-(prop_ren P M W R S);apply here.
Qed.
End ArithmeticFusedResidentDeletionInduction.
Print Assumptions ArithmeticFusedResidentDeletionInduction.induction.
