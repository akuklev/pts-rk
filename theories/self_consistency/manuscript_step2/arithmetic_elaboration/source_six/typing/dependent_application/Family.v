(** Graft an original rule 6 for F u : U_b from the family and operand
    proofs. A fixed price covers the new code and its exact child vector. *)
From Stdlib Require Import List Lia.
From ManuscriptAssignmentWeakening Require Constructor.
From ManuscriptComparisonNodes Require ClauseView.
From ManuscriptSourceTyping Require FormationSites Faithful PhysicalWrites.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage.
From ManuscriptObservationCost Require Payment CostProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticCheckerRules ArithmeticTreeCodes ArithmeticTermTowerBounds
 ArithmeticScopeConstructors ArithmeticSubstitutionConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation r6:=SubjectTags.application_case.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=TypingProgram.sort. Local Abbreviation ap:=TypingProgram.ap.
Local Abbreviation reg xs:=(fun i=>nth i xs Zero).
(* d,D,n,domain,family codomain,F,u,b,p_F,p_u,height *)
Definition fields (v:nat->term):=reg[v 0;v 1;v 2;Zero;v 3;v 4;v 5;v 6;U(v 7)].
Definition ps (v:nat->term):=reg[v 8;v 9].
Definition proof (v:nat->term):=Constructor.proof r6(fields v)(ps v).
Definition fee B:=Workspace.price(Workspace.price B).
Theorem build G Q R V H tags B v F hf u hu g
 (raw:derives G(model Q R(Succ Q)))(heights:derives G(Depth.model V H))(table:derives G(SubjectTags.model(Storage.ceiling Q)tags))
 (tiny:Workspace.small G v B)(rq:derives G(Le(fee B)Q))(rh:derives G(Le(fee B)V))
 (dep:derives G(row Q R Natural[v 0;v 2]))(ctx:derives G(row Q R Context[v 2;v 1]))
 (dom:derives G(row Q R Scope[v 2;v 3]))(cod:derives G(row Q R Scope[Succ(v 2);v 4]))
 (sf:derives G(row Q R Scope[v 2;v 5]))(su:derives G(row Q R Scope[v 2;v 6]))
 (cut:derives G(row Q R Substitute[Zero;v 6;v 4;U(v 7)]))(num:derives G(row Q R Natural[v 7;g]))
 (fn:derives G(row Q R Tree[v 8;tj(v 0)(v 1)(v 5)(binary TPi(v 3)(v 4))]))
 (arg:derives G(row Q R Tree[v 9;tj(v 0)(v 1)(v 6)(v 3)]))
 (fh:derives G(DepthView.below V H(v 8)(v 10)))(uh:derives G(DepthView.below V H(v 9)(v 10)))
 (fr:RuleStorage.ready G Q tags(v 8)F hf)(ur:RuleStorage.ready G Q tags(v 9)u hu):
 derives G(And(Faithful.formed Q R tags(v 0)(v 1)(ap(v 5)(v 6))(v 7)(proof v)(ap F u)(ap hf hu)g)
  (Depth.tree V H(proof v)(v 10))).
Proof.
 pose(a:=fields v). pose(p:=ps v). pose(x:=reg[F;hf;u;hu]).
 assert(gd:derives G(FormationSites.premises Q R ArithmeticCheckerRules.rule_application a))by
 exact(CostProgram.values G Q R [(Natural,[v 0;v 2]);(Context,[v 2;v 1]);(Scope,[v 2;v 3]);(Scope,[Succ(v 2);v 4]);
 (Scope,[v 2;v 5]);(Scope,[v 2;v 6]);(Substitute,[Zero;v 6;v 4;U(v 7)])](dep,(ctx,(dom,(cod,(sf,(su,(cut,tt)))))))).
 pose(pay:=fun t h=>Workspace.pay G t v B h tiny).
 assert(fit:derives G(Le(proof v)(Workspace.price B)))by exact(pay (proof Var)ltac:(vm_compute;lia)).
 assert(jfit:derives G(Le(codes(ClauseView.subjudgments r6 a))(Workspace.price B)))by
 exact(pay(codes(ClauseView.subjudgments r6(fields Var)))ltac:(vm_compute;lia)).
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(Workspace.price B))rq).
 assert(small:forall i,i<ArithmeticClauseFormula.local_count ArithmeticCheckerRules.rule_application->derives G(Le(a i)Q)).
 { pose(bounded:=fun k=>transitive _ _ _ _ (tiny k)(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G B)bq)).
   intros [|[|[|[|[|[|[|[|[|i]]]]]]]]] lim.
   - exact(bounded 0).
   - exact(bounded 1).
   - exact(bounded 2).
   - apply zero.
   - exact(bounded 3).
   - exact(bounded 4).
   - exact(bounded 5).
   - exact(bounded 6).
   - exact(transitive _ _ _ _ (pay(U(Var 7))ltac:(vm_compute;lia))bq).
   - exfalso;change (9+i<9) in lim;clear -lim;lia. }
 assert(kids:forall i c j,nth_error(Constructor.children r6 p)i=Some c->nth_error(ClauseView.subjudgments r6 a)i=Some j->derives G(row Q R Tree[c;j])).
 { intros [|[|[|i]]] c j K J;try discriminate.
   - change(Some(v 8)=Some c)in K;injection K as <-;injection J as <-;exact fn.
   - change(Some(v 9)=Some c)in K;injection K as <-;injection J as <-;exact arg. }
 assert(subheight:forall i c,nth_error(Constructor.children r6 p)i=Some c->derives G(DepthView.below V H c(v 10))).
 { intros [|[|[|i]]] c K;try discriminate;injection K as <-;first[exact fh|exact uh]. }
 assert(prev:RuleStorage.previous G Q tags r6(Constructor.registers r6 a p x))by exact(fr,ur).
 pose(made:=Constructor.typed G Q R V H tags(Workspace.price B)r6 a p x(v 10) raw heights table rq rh small
  (eq_reflexivity _ _)gd fit jfit(transitive _ _ _ _ (tiny 10)(ArithmeticTermTowerBounds.increasing 256 G B))kids subheight prev).
 pose(tr:=and_left _ _ _ made).
 pose(ready:=PhysicalWrites.source G Q tags r6 (Constructor.registers r6 a p x)table(Payment.within _ _ _ _ _ 0 tr)prev).
 exact(and_intro _ _ _ (and_intro _ _ _ tr(and_intro _ _ _ num ready))(and_left _ _ _(and_right _ _ _ made))).
Qed.
(* A sort-valued family needs just its numerical level and the raw code of
   the operand. Both primitive rows use the same fixed size bound. *)
Lemma sort_family G Q R B n u level g (raw:derives G(model Q R(Succ Q)))(space:derives G(Le(Workspace.price B)Q))
 (sn:derives G(Le n B))(su:derives G(Le u B))(sl:derives G(Le level B))
 (code:derives G(row Q R Code[u]))(num:derives G(row Q R Natural[level;g])):
 derives G(And(row Q R Scope[Succ n;U level])(row Q R Substitute[Zero;u;U level;U level])).
Proof.
 pose(v:=reg[n;u;level]). assert(sm:Workspace.small G v B)by(intros [|[|[|i]]];first[exact sn|exact su|exact sl|destruct i;apply zero]).
 pose(pay:=fun t h=>transitive _ _ _ _ (Workspace.pay G t v B h sm)space).
 apply and_intro.
 - exact(ArithmeticScopeConstructors.leaf G false _ _ _ _ _ raw num(eq_reflexivity _ _)
   (pay(invoke Scope[Succ(Var 0);U(Var 2)])ltac:(vm_compute;lia))).
 - exact(ArithmeticSubstitutionConstructors.copy G false _ _ Zero u level g raw code num(eq_reflexivity _ _)
   (pay(invoke Substitute[Zero;Var 1;U(Var 2);U(Var 2)])ltac:(vm_compute;lia))).
Qed.
Print Assumptions build.
Print Assumptions sort_family.
