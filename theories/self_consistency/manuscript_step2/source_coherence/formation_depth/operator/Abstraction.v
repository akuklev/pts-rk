(** The family of a principal abstraction is its second physical proof.
    Height and the old proof number need no synthesis of a maximum grade. *)
From Stdlib Require Import Lists.List Lia.
From ManuscriptFormationGraph Require Children ProductRows Application RuleGraph.
From ManuscriptFormationHeight Require Depth Original.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticClauseInvariant ArithmeticHornInstanceSyntax
 ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Definition label (a:env):=tj(a 0)(a 1)(binary TLam(a 4)(a 6))(binary TPi(a 4)(a 5)).
Definition kids (a:env):=[tj(a 0)(a 1)(a 4)(unary TSort(a 7));tj(a 3)(binary GExtend(a 1)(a 4))(a 5)(unary TSort(a 8));
  tj(a 3)(binary GExtend(a 1)(a 4))(a 6)(a 5)].
Definition goal W R V H d D A B p:=ProductRows.parts(Application.env_for W R V H d D A B p).
Lemma goal_ren W R V H d D A B p f:rename_formula f(goal W R V H d D A B p)=
 goal(rn f W)(rn f R)(rn f V)(rn f H)(rn f d)(rn f D)(rn f A)(rn f B)(rn f p).
Proof. unfold goal;rewrite ProductRows.parts_ren;reflexivity. Qed.
Theorem from_children G W R V H(a:env)p r cs
 (raw:derives G(model W R(Succ W)))(dim:derives G(Depth.model V H))(room:derives G(Le(Workspace.price W)V))
 (root:derives G(Eq(pair_term(label a)(pair_term r cs))p))
 (original:derives G(rr W R Tree[p;label a]))(list:derives G(rr W R Children[cs;codes(kids a)]))
 (guard:derives G(RuleGraph.guard W R RuleGraph.abstraction a)):
 derives G(goal W R V H(a 0)(a 1)(a 4)(a 5)p).
Proof.
 pose(depth:=Original.from_tree _ _ _ _ _ _ _ raw dim room original).
 eapply(Children.open_list G W R V H p(label a)r cs(kids a)p _ raw dim root list depth).
 intros J f ps mv0 len code rows;rewrite goal_ren.
 destruct(rows 0 ltac:(cbn;lia))as [dom [_ hd]]. destruct(rows 1 ltac:(cbn;lia))as [fam [_ hf]].
 cbn [kids nth] in dom,fam;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in dom,fam;
 rewrite ArithmeticBinaryConstructors.binary_rename in fam.
 pose(w:=fun i=>nth i[rn f(a 3);rn f(a 2);rn f(a 7);rn f(a 8);rn f(a 9);rn f(a 10);nth 0 ps Zero;nth 1 ps Zero]Zero).
 apply(ProductRows.put J _ w).
 unfold RuleGraph.guard in guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_lambda make
  ArithmeticClauseInvariant.values ArithmeticHornProofs.premises ArithmeticClauseInvariant.formulas map]in guard;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in guard;cbn [map subst_term]in guard.
 Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h)in pull x].
 Local Ltac num G W R mv0 guard x y:=let n:=fresh in assert(n:derives G(rr W R Natural[x;y]))by(pull guard);
   pose proof(mv0 _ n)as picked;rewrite fact_rename in picked;exact picked.
 unfold ProductRows.data;cbn [ArithmeticClauseInvariant.formulas].
 apply and_intro;[num G W R mv0 guard (a 0)(a 2)|apply and_intro;[num G W R mv0 guard (a 3)(Succ(a 2))|apply and_intro;[num G W R mv0 guard (a 7)(a 9)|apply and_intro;[num G W R mv0 guard (a 8)(a 10)|]]]].
 exact(and_intro _ _ _ dom(and_intro _ _ _ fam(and_intro _ _ _ hd(and_intro _ _ _ hf(eq_reflexivity _ _))))).
Qed.
Print Assumptions from_children.
