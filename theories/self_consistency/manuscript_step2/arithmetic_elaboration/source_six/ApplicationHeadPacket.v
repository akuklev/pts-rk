(** Bounded original typing-application head retaining the actual parent
    tag row across an arbitrary sequence of conversions. *)
From ManuscriptSourceSix Require Export ApplicationChildren SelectionBounds.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticUniversalBlocks ArithmeticWitnessAssignments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation st:=subst_term. Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Local Abbreviation ap:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Definition rows (e:nat->term) A B T p q:=
 let d:=e 3 in let D:=e 4 in let f:=e 5 in let u:=e 6 in let c:=ApplicationChildren.code d D f u A B T p q in
 And(fact(e 1)(Succ(e 0))Children[codes[p;q];codes[tj d D f(pi A B);tj d D u A]])
 (And(fact(e 1)(Succ(e 0))Tree[c;tj d D(ap f u)T])(SubjectTags.row(ceiling(e 0))(e 2)c(e 7)(e 8))).
Definition head (e:nat->term):=ArithmeticBoundedQuantifierBlocks.exists_block 5(e 0)
 (rows(SignedFamily.act(up 5)e)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)).
Lemma code_sub d C f u A B T p q z:st z(ApplicationChildren.code d C f u A B T p q)=
 ApplicationChildren.code(st z d)(st z C)(st z f)(st z u)(st z A)(st z B)(st z T)(st z p)(st z q).
Proof. reflexivity. Qed.
Lemma rows_sub e A B T p q z:subst_formula z(rows e A B T p q)=
 rows(SignedFamily.act(st z)e)(st z A)(st z B)(st z T)(st z p)(st z q).
Proof.
 unfold rows,SubjectTags.row;cbn[subst_formula];rewrite !fact_subst;cbn[map].
 reflexivity.
Qed.
Lemma head_sub e z:subst_formula z(head e)=head(SignedFamily.act(st z)e).
Proof. unfold head;rewrite ArithmeticGroundHornSyntax.block_subst,rows_sub.
 unfold rows,SignedFamily.act;cbn beta;rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma head_ren e z:rename_formula z(head e)=head(SignedFamily.act(rn z)e).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,head_sub;unfold head,rows,SignedFamily.act;cbn beta;
 rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma small e:bounded(head e).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold rows;apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma store G e A B T p q (facts:derives G(rows e A B T p q))(paid:forall i,i<5->derives G(Le(SignedRows.regs[A;B;T;p;q]i)(e 0))):
 derives G(head e).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 5 _ _ (SignedRows.regs[A;B;T;p;q]));[exact paid|].
 rewrite rows_sub;unfold rows,SignedFamily.act;cbn beta;rewrite !ArithmeticLocalAssignments.assign_up;exact facts. Qed.
Definition env W R H d C f u x h:=SignedRows.regs[W;R;H;d;C;f;u;x;h].
Lemma move_head G W R H d C f u x h d' C' f' u'
 (D:derives G(Eq d d'))(C0:derives G(Eq C C'))(F:derives G(Eq f f'))(U:derives G(Eq u u'))
 (found:derives G(head(env W R H d C f u x h))):derives G(head(env W R H d' C' f' u' x h)).
Proof.
 pose(hd:=eq_subst G d d'(head(env(sh W)(sh R)(sh H)(Var 0)(sh C)(sh f)(sh u)(sh x)(sh h)))).
 pose(hC:=eq_subst G C C'(head(env(sh W)(sh R)(sh H)(sh d')(Var 0)(sh f)(sh u)(sh x)(sh h)))).
 pose(hf:=eq_subst G f f'(head(env(sh W)(sh R)(sh H)(sh d')(sh C')(Var 0)(sh u)(sh x)(sh h)))).
 pose(hu:=eq_subst G u u'(head(env(sh W)(sh R)(sh H)(sh d')(sh C')(sh f')(Var 0)(sh x)(sh h)))).
 unfold inst in hd,hC,hf,hu;repeat rewrite head_sub in hd;repeat rewrite head_sub in hC;repeat rewrite head_sub in hf;repeat rewrite head_sub in hu.
 unfold head,rows,SignedFamily.act,env,SignedRows.regs in hd,hC,hf,hu|-*;cbn[nth]in hd,hC,hf,hu|-*.
 rewrite !instantiate_shift_term in hd,hC,hf,hu;exact(hu U(hf F(hC C0(hd D found)))).
Qed.
Print Assumptions small.
Print Assumptions store.
Print Assumptions move_head.
