(** Object-EA induction on the symbolic amount, always returning to the same
    raw and six models. Two bounded locals are the actual offset endpoints. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryTraversal ArithmeticOffsetShiftProgram ArithmeticEquality
 ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticCallBounds ArithmeticFiniteSetActions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticSubstitutionComposition.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptErasureLifting Require Export OffsetJoin.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition task(e:env)d u v:=Imp(Le d(e 5))(Imp(off true e d u)(Imp(off false e d v)(out e d u v))).
Lemma task_sub e d u v s:subst_formula s(task e d u v)=task(mapped(st s)e)(st s d)(st s u)(st s v).
Proof. unfold task,out;cbn[subst_formula];rewrite !off_sub,paired_sub;reflexivity. Qed.
Lemma task_ren e d u v f:rename_formula f(task e d u v)=task(mapped(rn f)e)(rn f d)(rn f u)(rn f v).
Proof. unfold task;cbn[rename_formula];rewrite !off_ren,out_ren;reflexivity. Qed.
Definition schema(_:bool):=task(fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Lemma matrix e d x b:BoundedWalk.instance 2 schema b e d x=task e d(x 0)(x 1).
Proof. unfold BoundedWalk.instance,schema;rewrite task_sub;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. unfold schema,task,out,active;repeat first[apply bounded_imp|apply bounded_and|apply ArithmeticOffsetShiftProgram.fact_bounded|apply fact_bounded|constructor]. Qed.
Definition past e d:=BoundedWalk.past(BoundedWalk.both 2 schema)e d.
Definition locals u v i:=nth i[u;v]Zero.
Lemma fit G e d u v (x:derives G(off true e d u))(y:derives G(off false e d v)):
 forall i,i<2->derives G(Le(locals u v i)(e 0)).
Proof. intros [|[|i]] h;first[exact(field _ _ true _ _ x)|exact(field _ _ false _ _ y)|lia]. Qed.
Lemma invoke G e d u v (h:derives G(task e d u v))(lim:derives G(Le d(e 5)))
 (x:derives G(off true e d u))(y:derives G(off false e d v)):derives G(out e d u v).
Proof. exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h lim)x)y). Qed.
Lemma predecessor G e d j u v (H:derives G(past e d))(lt:derives G(Le(Succ j)d))(lim:derives G(Le j(e 5)))
 (x:derives G(off true e j u))(y:derives G(off false e j v)):derives G(out e j u v).
Proof.
 pose proof(BoundedWalk.child G 2 schema true e d j(locals u v)H lt(fit _ _ _ _ _ x y))as c.
 rewrite matrix in c;exact(invoke _ _ _ _ _ c lim x y).
Qed.
Lemma successor G e d j u v (B:derives G(basis e))(H:derives G(past e d))(lt:derives G(Le(Succ j)d))
 (lim:derives G(Le(Succ j)(e 5)))(x:derives G(off true e(Succ j)u))(y:derives G(off false e(Succ j)v)):
 derives G(out e(Succ j)u v).
Proof.
 pose(sm:=ArithmeticCallBounds.forget_successor _ _ _ lim).
 eapply(prior_offset _ _ true _ _ B sm);intros J f mv t s;rewrite out_ren.
 pose proof(mv _ B)as b1;rewrite basis_ren in b1.
 eapply(prior_offset _ _ false _ _ b1 (mv _ sm));intros K g mg a r;rewrite out_ren.
 pose proof(mg _ b1)as b2;rewrite basis_ren in b2.
 pose proof(mg _ s)as s2;rewrite off_ren in s2.
 pose proof(mv _ H)as h1;unfold past in h1;rewrite BoundedWalk.past_ren in h1.
 pose proof(mg _ h1)as h2;rewrite BoundedWalk.past_ren in h2.
 pose proof(mv _ x)as x1;pose proof(mv _ y)as y1;rewrite off_ren in x1,y1.
 pose proof(mg _ x1)as x2;pose proof(mg _ y1)as y2;rewrite off_ren in x2,y2.
 exact(OffsetJoin.next _ _ _ _ _ _ _ b2(mg _ (mv _ lim))s2 x2 r y2
 (predecessor _ _ _ _ _ _ h2(mg _ (mv _ lt))(mg _ (mv _ sm))s2 r)).
Qed.
Lemma equal_task G e d j u v (eq:derives G(Eq j d))(row:derives G(task e j u v)):derives G(task e d u v).
Proof.
 pose proof(eq_subst G j d(task(mapped shift_term e)(Var 0)(shift_term u)(shift_term v)))as h.
 unfold inst in h;rewrite !task_sub,!instantiate_shift_term in h;unfold task,off,out,active,term_at,mapped in h;
 rewrite !instantiate_shift_term in h;exact(h eq row).
Qed.
Lemma origin G e u v (B:derives G(basis e)):derives G(task e Zero u v).
Proof. do 3 apply imp_intro;eapply OffsetJoin.zero;[do 3 apply under;exact B|apply under,here|apply here]. Qed.
Lemma next_task G e d j u v (B:derives G(basis e))(H:derives G(past e d))(lt:derives G(Le(Succ j)d)):
 derives G(task e(Succ j)u v).
Proof. do 3 apply imp_intro;eapply successor;[do 3 apply under;exact B|do 3 apply under;exact H|do 3 apply under;exact lt|
 do 2 apply under;apply here|apply under,here|apply here]. Qed.
Lemma advance G e d b(B:derives G(subst_formula e(basis Var)))(H:derives G(past e d)):
 derives G(BoundedWalk.instance 2 schema b e d Var).
Proof.
 rewrite matrix;rewrite basis_sub in B.
 eapply or_elim;[exact(ArithmeticNormalHistoryTraversal.split G d)| |].
 - apply(equal_task _ _ _ Zero);[apply symmetry,here|apply origin,under;exact B].
 - eapply ex_elim;[apply here|].
   match goal with |-derives (?A::map shift_formula ?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder C A);pose(q:=and_right _ _ _(here (map shift_formula C) A))end.
   unfold shift_formula;rewrite task_ren.
   pose proof(m _ (under _ _ _ B))as bm;rewrite basis_ren in bm.
   pose proof(m _ (under _ _ _ H))as hm;unfold past in hm;rewrite BoundedWalk.past_ren in hm.
   apply(equal_task _ _ _ (Succ(Var 0)));[exact(symmetry _ _ _ q)|].
   eapply next_task;[exact bm|exact hm|eapply right_equality;[apply symmetry;exact q|apply reflexive]].
Qed.
Theorem commute G e d u v (B:derives G(basis e))(lim:derives G(Le d(e 5)))(x:derives G(off true e d u))(y:derives G(off false e d v)):
 derives G(out e d u v).
Proof.
 pose proof(BoundedWalk.all 2 schema(basis Var)small advance G e ltac:(rewrite basis_sub;exact B))as all.
 pose proof(all_elim _ _ d all)as a;rewrite BoundedWalk.prop_inst in a.
 pose proof(BoundedWalk.read _ _ _ true _ _ _ a(fit _ _ _ _ _ x y))as q;rewrite matrix in q.
 exact(invoke _ _ _ _ _ q lim x y).
Qed.
Print Assumptions commute.
