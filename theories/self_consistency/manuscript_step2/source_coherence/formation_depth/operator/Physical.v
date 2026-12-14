(** Read the domain and codomain of a physical rule-5 operator directly
    from its original Tree. The serialized rule payload and child list may
    be arbitrary; no decoded guard, numeral, or height is an input. *)
From Stdlib Require Import Lists.List Lia.
From ManuscriptFormationOperator Require Abstraction Aligned.
From ManuscriptFormationGraph Require AppView ProductRows RuleGraph.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction ArithmeticTreeCodes
 ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticCheckerRules
 ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st:=subst_term.
Definition label (e:env):=tj(e 4)(e 5)(binary TLam(e 6)(e 8))(binary TPi(e 6)(e 7)).
Definition stamp (e:env):=pair_term(label e)(pair_term(pair_term(nc 5)(e 9))(e 10)).
Definition want (e:env)c:=Abstraction.goal(e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6)(e 7)c.
Definition task e c:=Imp(Eq c(stamp e))(want e c).
Definition invariant:=task(fun i=>Var(2+i))(Var 1).
Definition ambient:=And(Depth.model(Var 2)(Var 3))(Le(Workspace.price(Var 0))(Var 2)).
Lemma stamp_sub e s:st s(stamp e)=stamp(fun i=>st s(e i)).
Proof. unfold stamp,label;rewrite !ArithmeticCallSyntax.pair_subst,ProductRows.tj_sub,!ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma task_sub e c s:subst_formula s(task e c)=task(fun i=>st s(e i))(st s c).
Proof. unfold task,want,Abstraction.goal;cbn [subst_formula];rewrite stamp_sub,ProductRows.parts_sub;reflexivity. Qed.
Lemma at_proof e c j:result invariant e c j=task e c.
Proof. unfold result,invariant;rewrite task_sub;reflexivity. Qed.
Lemma small:bounded invariant.
Proof. unfold invariant,task;apply bounded_imp;[constructor|apply ProductRows.bounded_parts]. Qed.
Lemma wrong G e c j tag v cs (bad:encode_nat tag<>encode_nat 5)
 (shape:derives G(Eq(pair_term j(pair_term(pair_term(nc tag)v)cs))c)):derives G(task e c).
Proof.
 apply imp_intro,false_elim.
 refine(AppView.literal_disjoint _ _ _ bad _).
 eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second.
 exact(ArithmeticEquality.transitivity _ _ _ _ (under G (Eq c(stamp e)) _ shape)(here _ _)).
Qed.
Lemma selected G e a c r cs (paid:assumptions G ambient e)(raw:certificate G e)
 (root:derives G(Eq(pair_term(Abstraction.label a)(pair_term r cs))c))
 (tr:derives G(source e c(Abstraction.label a)))
 (children:derives G(fact(e 1)(Succ(e 0))Children[cs;codes(Abstraction.kids a)]))
 (guard:derives G(RuleGraph.guard(e 0)(e 1)RuleGraph.abstraction a)):derives G(task e c).
Proof.
 unfold ambient,assumptions in paid;cbn [subst_formula] in paid;rewrite Depth.model_sub in paid.
 pose(parts:=Abstraction.from_children G (e 0)(e 1)(e 2)(e 3)a c r cs raw(and_left _ _ _ paid)(and_right _ _ _ paid)root tr children guard).
 apply imp_intro.
 pose(same:=ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticEquality.transitivity _ _ _ _ (under G (Eq c(stamp e)) _ root)(here G(Eq c(stamp e))))).
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ same)as [d [D [_ product]]].
 exact(Aligned.retarget _ _ _ _ _ _ _ _ _ _ _ _ _ _ d D
  (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ product)(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ product)(under G (Eq c(stamp e)) _ parts)).
Qed.
Local Opaque task want Abstraction.label Abstraction.kids.
Theorem rules:rule_cases invariant ambient.
Proof.
 unfold rule_cases;cbn [ArithmeticCheckerRules.rules cases_for all_layouts fst snd].
 repeat lazymatch goal with |-(_*_)%type=>split end;try exact tt.
 all:intros G e c cs paid raw root tr ls tests guards kids0;rewrite at_proof.
 all:cbn [judgment rule_code subgoals] in root,ls,tr.
 all:try solve[eapply wrong;[|exact root];discriminate].
 eapply(selected G e Var c _ cs paid raw root tr ls);exact guards.
Qed.
Theorem from_tree G e (raw:certificate G e)(dim:derives G(Depth.model(e 2)(e 3)))
 (room:derives G(Le(Workspace.price(e 0))(e 2)))(tr:derives G(source e(stamp e)(label e))):
 derives G(want e(stamp e)).
Proof.
 assert(paid:assumptions G ambient e).
 { unfold assumptions,ambient;cbn [subst_formula];rewrite Depth.model_sub;exact(and_intro _ _ _ dim room). }
 pose proof(tree G invariant ambient e(stamp e)(label e)small rules paid raw tr)as claim.
 rewrite at_proof in claim;exact(imp_elim _ _ _ claim(eq_reflexivity _ _)).
Qed.
Print Assumptions from_tree.
