(** Construct a chosen original typing from its transformed raw guards and
    measured children. The rule, proof code, height and full subject tag use
    the same registers. This covers the physical conversion child as well
    as the two binder rules. *)
From Stdlib Require Import List Lia.
From ManuscriptAssignmentWeakening Require Graft.
From ManuscriptComparisonNodes Require ClauseView TaggedNode NodeView.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptFormationHeight Require Depth DepthView Construct.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage Storage.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticGroundClauseConstruction ArithmeticCheckerRules ArithmeticTreeCodes ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition children k (p:nat->term):=map p(seq 0(SubjectTags.kids k)).
Definition registers k a p (x:nat->term)i:=nth i(ClauseView.judgment_of k a::TaggedNode.parameters k a++
  children k p++map x(seq 0 4))Zero.
Definition proof k a p:=NodeView.node k a(codes(children k p)).
Lemma same k a p x:SubjectTags.node k(registers k a p x)=proof k a p.
Proof. destruct k;reflexivity. Qed.
Lemma lengths k p a:length(children k p)=length(ClauseView.subjudgments k a).
Proof. destruct k;reflexivity. Qed.
Lemma rule G W R B k a p (M:derives G(raw W R))(room:derives G(Le(Workspace.price B)W))
 (small:forall i,i<ArithmeticClauseFormula.local_count(ClauseView.clause k)->derives G(Le(a i)W))
 (tests:derives G(ClauseView.tests k a))(gd:derives G(FormationSites.premises W R (ClauseView.clause k)a))
 (fit:derives G(Le(proof k a p)B))(js:derives G(Le(codes(ClauseView.subjudgments k a))B)):
 derives G(row W R Rule[ClauseView.key k a;ClauseView.judgment_of k a;codes(ClauseView.subjudgments k a)]).
Proof.
 pose(jf:=Construct.left_bound _ _ _ _ fit).
 pose(kf:=Construct.left_bound _ _ _ _(Construct.right_bound _ _ _ _ fit)).
 pose(reg:=fun i=>nth i[ClauseView.key k a;ClauseView.judgment_of k a;codes(ClauseView.subjudgments k a)]Zero).
 assert(paid:Workspace.small G reg B)by(intros[|[|[|i]]];first[exact kf|exact jf|exact js|destruct i;apply zero]).
 pose proof(Workspace.pay G(invoke Rule[Var 0;Var 1;Var 2])reg B ltac:(vm_compute;lia)paid)as cost.
 rewrite ArithmeticCallSyntax.invoke_subst in cost.
 eapply(ArithmeticGroundClauseConstruction.original_instance G (ClauseView.clause k)(67+SubjectTags.rank k) W R a _).
 - destruct k;reflexivity.
 - exact M.
 - exact small.
 - destruct k;apply eq_reflexivity.
 - destruct k;exact tests.
 - destruct k;exact gd.
 - exact(transitive _ _ _ _ cost room).
Qed.

Theorem typed G W R V H T B k a p x h
 (q:=proof k a p)(r:=registers k a p x)(js:=ClauseView.subjudgments k a)
 (M:derives G(raw W R))(D:derives G(Depth.model V H))(tags:derives G(SubjectTags.model(Storage.ceiling W)T))
 (rw:derives G(Le(Workspace.price B)W))(dw:derives G(Le(Workspace.price B)V))
 (small:forall i,i<ArithmeticClauseFormula.local_count(ClauseView.clause k)->derives G(Le(a i)W))
 (tests:derives G(ClauseView.tests k a))(guards:derives G(FormationSites.premises W R(ClauseView.clause k)a))
 (fit:derives G(Le q B))(jfit:derives G(Le(codes js)B))(hfit:derives G(Le h B))
 (kids:forall i c u,nth_error(children k p)i=Some c->nth_error js i=Some u->derives G(row W R Tree[c;u]))
 (below:forall i c,nth_error(children k p)i=Some c->derives G(DepthView.below V H c h))
 (fields:RuleStorage.previous G W T k r):
 derives G(And(row W R Tree[q;ClauseView.judgment_of k a])(And(Depth.tree V H q h)
 (SubjectTags.row(Storage.ceiling W)T q(SubjectTags.data k r)(SubjectTags.marks k r)))).
Proof.
 pose(guard:=rule _ _ _ _ _ _ _ M rw small tests guards fit jfit).
 pose(all:=Graft.measured _ _ _ _ _ _ _ _ _ _ _ M D rw dw guard(lengths k p a)fit jfit hfit kids below).
 pose(tree:=and_left _ _ _ all).
 apply and_intro;[exact tree|apply and_intro;[exact(and_right _ _ _ all)|]].
 assert(paid:derives G(Le(SubjectTags.node k r)W))by(unfold r;rewrite same;exact(Payment.within _ _ _ _ _ 0 tree)).
 pose proof(RuleStorage.present _ _ _ _ _ _(RuleStorage.seal G W T k r tags paid fields)) as written.
 unfold r in written;rewrite same in written;exact written.
Qed.
Print Assumptions typed.
