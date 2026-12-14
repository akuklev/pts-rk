(** On the copied signed spine, the induction result can depend on both
    output fields of the actual sweep. Its quantifiers fit the pass table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticDiscreteOrder ArithmeticClauseAssignments ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticRankedOccurrenceInduction ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSpineSweepDemand.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Definition grid(e:fs)i:=e(24+i).
Definition edge(e:fs)u a y b:=seen(grid e)(e 30)u a y b.
Definition result R e t T l u a y b:=test R e t T l u a(pair y b).
Definition point R e t T l u a y b:=Imp(edge e u a y b)(result R e t T l u a y b).
Definition line R(e:fs)t T l u a:=ArithmeticBoundedQuantifierBlocks.alls 2(e 24)(point R(rr(fun i=>2+i)e)(up 2 t)(up 2 T)(up 2 l)(up 2 u)(up 2 a)(Var 1)(Var 0)).
Lemma point_ext R e z t T l u a y b (eq:forall i,e i=z i):point R e t T l u a y b=point R z t T l u a y b.
Proof. unfold point,edge,seen,grid,result;rewrite !eq,(ArithmeticRankedOccurrenceInduction.test_ext R e z _ _ _ _ _ _ eq);reflexivity. Qed.
Lemma point_ren R e t T l u a y b f:rename_formula f(point R e t T l u a y b)=point R(rr f e)(rn f t)(rn f T)(rn f l)(rn f u)(rn f a)(rn f y)(rn f b).
Proof. unfold point,result,edge,seen;cbn[rename_formula];rewrite ArithmeticLiftedPassProgram.fact_ren,ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma point_sub R e t T l u a y b f:subst_formula f(point R e t T l u a y b)=point R(ss f e)(st f t)(st f T)(st f l)(st f u)(st f a)(st f y)(st f b).
Proof. unfold point,result,edge,seen,ArithmeticLiftedPassProgram.fact;cbn[subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticRankedOccurrenceInduction.test_subst,ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma line_ext R e z t T l u a(eq:forall i,e i=z i):line R e t T l u a=line R z t T l u a.
Proof. unfold line;rewrite eq;f_equal;apply point_ext;intro i;unfold rr;rewrite eq;reflexivity. Qed.
Lemma line_ren R e t T l u a f:rename_formula f(line R e t T l u a)=line R(rr f e)(rn f t)(rn f T)(rn f l)(rn f u)(rn f a).
Proof. unfold line;rewrite all_block_rename,point_ren,!up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma line_sub R e t T l u a f:subst_formula f(line R e t T l u a)=line R(ss f e)(st f t)(st f T)(st f l)(st f u)(st f a).
Proof. unfold line;rewrite block_subst,point_sub,!lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Definition motive R:=ArithmeticRankedOccurrenceInduction.Motive(fun e _ t T l u a=>line R e t T l u a)
 (fun e d t T l u a=>ltac:(apply alls_bounded;unfold point;apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded]))
 (fun e z d t T l u a eq=>line_ext R e z t T l u a eq)(fun e d t T l u a f=>line_ren R e t T l u a f)(fun e d t T l u a f=>line_sub R e t T l u a f).
Lemma use G R e t T l u a y b (rows:derives G(line R e t T l u a))(step:derives G(edge e u a y b)):derives G(result R e t T l u a y b).
Proof.
 pose(w:=fun i=>nth i[b;y]Zero).
 assert(B:forall i,i<2->derives G(Le(w i)(e 24))).
 { intros [|[|i]] small;try lia;apply ArithmeticDiscreteOrder.reflects;first[exact(ArithmeticCheckerFacts.field_bound G _ _ Shift[e 30;u;a;y;b]4 step)|exact(ArithmeticCheckerFacts.field_bound G _ _ Shift[e 30;u;a;y;b]3 step)]. }
 pose proof(assigned 2 G(e 24)_ w B rows)as val.
 rewrite point_sub,!assign_up,(point_ext R _ e _ _ _ _ _ _ _ (fun i=>assign_up 2 w(e i)))in val;exact(imp_elim _ _ _ val step).
Qed.
Lemma introduce G R e t T l u a (go:forall K f y b,mv G K f->derives K(edge(rr f e)(rn f u)(rn f a)y b)->
 derives K(result R(rr f e)(rn f t)(rn f T)(rn f l)(rn f u)(rn f a)y b)):derives G(line R e t T l u a).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?H::?K) _=>pose(ext:=ArithmeticSourceModelWitnesses.under_block 2 G(e 24)H)end.
 exact(go _ (fun i=>2+i)(Var 1)(Var 0)ext(here _ _)).
Qed.
End ArithmeticDevelopedSpineSweepDemand.
Print Assumptions ArithmeticDevelopedSpineSweepDemand.use.
