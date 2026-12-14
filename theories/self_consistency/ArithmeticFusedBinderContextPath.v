(** A bounded path of actual context extensions. Its induction rule can be
    instantiated after a checker for a hidden classifier has been allocated. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticFormulaActions ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteSets ArithmeticBoundedDigits ArithmeticTermTowerBounds
 ArithmeticFusedPathClosure ArithmeticFusedSymbolicVectorCode ArithmeticFusedSymbolicVectorClock ArithmeticGuardedStreamCertificate ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticParallelPassObservation ArithmeticFusedSymbolicPathPrices ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetContextData ArithmeticDigitSubstitution ArithmeticCallBounds.
Module ArithmeticFusedBinderContextPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation val:=(ArithmeticFusedSymbolicVectorClock.value 3).
Definition slots n k C i:=nth i[n;k;C]Zero.
Definition node n k C:=ArithmeticFusedSymbolicVectorCode.code 3(slots n k C).
Definition limit W:=it 108 W.
Lemma node_ren n k C f:rn f(node n k C)=node(rn f n)(rn f k)(rn f C).
Proof. unfold node;rewrite ArithmeticFusedSymbolicVectorCode.code_ren;reflexivity. Qed.
Lemma node_sub n k C f:st f(node n k C)=node(st f n)(st f k)(st f C).
Proof. unfold node;rewrite ArithmeticFusedSymbolicVectorCode.code_sub;reflexivity. Qed.
Definition closed_at W U n k C a:=Imp(Le(Succ n)W)(Imp(Le(Succ k)W)(Imp(Le(xt C a)W)(Imp(mem U(node n k C))(mem U(node(Succ n)(Succ k)(xt C a)))))).
Definition closed W U:=alls 4 W(closed_at(up 4 W)(up 4 U)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition guard W:=closed(shift_term W)(Var 0).
Definition path W n0 C0 n k C:=ArithmeticFusedPathClosure.path(limit W)(guard W)(node n0 Zero C0)(node n k C).
Lemma at_ren W U n k C a f:rename_formula f(closed_at W U n k C a)=closed_at(rn f W)(rn f U)(rn f n)(rn f k)(rn f C)(rn f a).
Proof. unfold closed_at;cbn[rename_formula];rewrite !ArithmeticFiniteSetActions.member_rename,!node_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma at_sub W U n k C a f:subst_formula f(closed_at W U n k C a)=closed_at(st f W)(st f U)(st f n)(st f k)(st f C)(st f a).
Proof. unfold closed_at;cbn[subst_formula];rewrite !ArithmeticFiniteSetActions.member_subst,!node_sub,!ArithmeticOffsetContextData.binary_subst;reflexivity. Qed.
Lemma closed_ren W U f:rename_formula f(closed W U)=closed(rn f W)(rn f U).
Proof. unfold closed;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,at_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma closed_sub W U f:subst_formula f(closed W U)=closed(st f W)(st f U).
Proof. unfold closed;rewrite ArithmeticUniversalBlocks.block_subst,at_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma guard_ren W f:rename_formula(lift_rename f)(guard W)=guard(rn f W).
Proof. unfold guard;rewrite closed_ren,ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma guard_sub W f:subst_formula(lift_subst f)(guard W)=guard(st f W).
Proof. unfold guard;rewrite closed_sub,ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma guard_inst W U:inst U(guard W)=closed W U.
Proof. unfold guard,inst;rewrite closed_sub,instantiate_shift_term;reflexivity. Qed.
Lemma path_ren W n0 C0 n k C f:rename_formula f(path W n0 C0 n k C)=path(rn f W)(rn f n0)(rn f C0)(rn f n)(rn f k)(rn f C).
Proof. unfold path,limit;rewrite ArithmeticFusedPathClosure.path_ren,ArithmeticTermTowerBounds.iterate_rename,guard_ren,!node_ren;reflexivity. Qed.
Lemma path_sub W n0 C0 n k C f:subst_formula f(path W n0 C0 n k C)=path(st f W)(st f n0)(st f C0)(st f n)(st f k)(st f C).
Proof. unfold path,limit;rewrite ArithmeticFusedPathClosure.path_sub,ArithmeticTermTowerBounds.iterate_subst,guard_sub,!node_sub;reflexivity. Qed.
Lemma bounded_path W n0 C0 n k C:bounded(path W n0 C0 n k C).
Proof. apply ArithmeticFusedPathClosure.path_bounded,ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold closed_at;
 repeat first[apply bounded_imp|apply bounded_le|apply ArithmeticBoundedDigits.digit_bounded]. Qed.
Lemma room G W n k C (bn:derives G(Le n W))(bk:derives G(Le k W))(bc:derives G(Le C W)):derives G(Le(node n k C)(limit W)).
Proof. exact(ArithmeticGuardedStreamCertificate.tuple_bound G[n;k;C]W(bn,(bk,(bc,tt)))). Qed.
Definition initial G W n C (bn:derives G(Le n W))(bc:derives G(Le C W)):derives G(path W n C n Zero C).
Proof. apply ArithmeticFusedPathClosure.identity,room;[exact bn|apply zero|exact bc]. Qed.
Lemma close_step G W U n k C a (cl:derives G(closed W U))(bn:derives G(Le(Succ n)W))(bk:derives G(Le(Succ k)W))
 (bc:derives G(Le(xt C a)W))(stored:derives G(mem U(node n k C))):derives G(mem U(node(Succ n)(Succ k)(xt C a))).
Proof.
 pose(f:=fun i=>nth i[a;C;k;n]Zero).
 assert(fit:forall i,i<4->derives G(Le(f i)W)).
 {intros [|[|[|[|i]]]] h;try lia;cbn[f nth].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact bc].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact bc].
 - apply ArithmeticCallBounds.forget_successor;exact bk.
 - apply ArithmeticCallBounds.forget_successor;exact bn. }
 pose proof(ArithmeticUniversalBlocks.assigned 4 G _ _ f fit cl)as a0;rewrite at_sub,!ArithmeticLocalAssignments.assign_up in a0.
 exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ a0 bn)bk)bc)stored).
Qed.
Theorem extend G W n0 C0 n k C a (old:derives G(path W n0 C0 n k C))(bn:derives G(Le(Succ n)W))(bk:derives G(Le(Succ k)W))(bc:derives G(Le(xt C a)W)):
 derives G(path W n0 C0(Succ n)(Succ k)(xt C a)).
Proof.
 eapply ArithmeticFusedPathClosure.compose;[exact old|]. eapply ArithmeticFusedPathClosure.edge;[exact(and_left _ _ _ (and_right _ _ _ old))|exact(room _ _ _ _ _ bn bk bc)|].
 intros J f m U _ cl inside;rewrite guard_ren,guard_inst in cl;rewrite node_ren in inside|-*;rewrite ArithmeticBinaryConstructors.binary_rename.
 eapply close_step;[exact cl|exact(m _ bn)|exact(m _ bk)| |exact inside].
 pose proof(m _ bc)as sz;cbn[rename_formula]in sz;rewrite ArithmeticBinaryConstructors.binary_rename in sz;exact sz.
Qed.
Lemma val_comp A env s f g:val A(rr g(rr f env))s=val A(rr(fun i=>g(f i))env)s.
Proof. apply ArithmeticFusedSymbolicVectorClock.value_ext;[intro i;apply rename_term_comp|reflexivity]. Qed.
Definition preserves G W A env:=forall J f n k C a,mv G J f->
 derives J(Le(Succ n)(rn f W))->derives J(Le(Succ k)(rn f W))->derives J(Le(xt C a)(rn f W))->
 derives J(val A(rr f env)(slots n k C))->derives J(val A(rr f env)(slots(Succ n)(Succ k)(xt C a))).
Theorem travel G W n0 C0 n k C A env (ba:bounded A)(path0:derives G(path W n0 C0 n k C))
 (start:derives G(val A env(slots n0 Zero C0)))(step:preserves G W A env):derives G(val A env(slots n k C)).
Proof.
 eapply (ArithmeticFusedSymbolicVectorCode.unpack G 3(limit W)A env(slots n k C)).
 rewrite <-ArithmeticFusedSymbolicVectorCode.inst_pred.
 eapply ArithmeticFusedPathClosure.induction;[apply ArithmeticFusedSymbolicVectorCode.bounded_test;exact ba|exact path0| |].
 - rewrite ArithmeticFusedSymbolicVectorCode.inst_pred;eapply ArithmeticFusedSymbolicVectorCode.pack;[|exact start].
   exact(ArithmeticFusedSymbolicPathPrices.slot G 3(limit W)(slots n0 Zero C0)(and_left _ _ _ path0)).
 - intros J f m U tt0;rewrite guard_ren,guard_inst.
   rewrite ArithmeticFusedSymbolicVectorCode.ren_pred in tt0;unfold limit in tt0;rewrite !ArithmeticTermTowerBounds.iterate_rename in tt0.
   apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro.
   set(g:=fun i=>4+i). set(W1:=rn f W).
   match goal with |-derives (?H::?H0::?H1::?H2::?B) _=>pose(L:=H::H0::H1::H2::B);pose(stored:=here (H0::H1::H2::B) H);
    assert(more:mv J L g)by(intros Z h;do 4 apply under;apply ArithmeticBoundedQuantifierBlocks.push;exact h) end.
   assert(n1:derives L(Le(Succ(Var 3))(rn g W1)))by(do 3 apply under;apply here).
   assert(k1:derives L(Le(Succ(Var 2))(rn g W1)))by(do 2 apply under;apply here).
   assert(c1:derives L(Le(xt(Var 1)(Var 0))(rn g W1)))by(apply under,here).
   pose proof(more _ tt0)as table;rewrite ArithmeticFiniteSetActions.realizes_rename,ArithmeticFusedSymbolicVectorCode.ren_pred in table;
   cbn[rename_term]in table;rewrite !ArithmeticTermTowerBounds.iterate_rename in table.
   pose(bn:=ArithmeticCallBounds.forget_successor _ _ _ n1). pose(bk:=ArithmeticCallBounds.forget_successor _ _ _ k1).
   pose(bc:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound L GExtend(Var 1)(Var 0)))c1).
   pose(old:=room _ _ _ _ _ bn bk bc). pose(new:=room _ _ _ _ _ n1 k1 c1).
   pose(cur:=ArithmeticFusedSymbolicVectorCode.get L 3 _ A _ _ _ (slots(Var 3)(Var 2)(Var 1))table old stored).
   pose(next:=slots(Succ(Var 3))(Succ(Var 2))(xt(Var 1)(Var 0))).
   apply(ArithmeticFusedSymbolicVectorCode.put L 3 _ A _ _ _ next table new (ArithmeticFusedSymbolicPathPrices.slot _ 3 _ next new)).
   rewrite val_comp in cur|-*.
   eapply(step L(fun i=>g(f i))(Var 3)(Var 2)(Var 1)(Var 0)(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more));[| | |exact cur];
    rewrite <-rename_term_comp;assumption.
Qed.
End ArithmeticFusedBinderContextPath.
Print Assumptions ArithmeticFusedBinderContextPath.extend.
Print Assumptions ArithmeticFusedBinderContextPath.travel.
