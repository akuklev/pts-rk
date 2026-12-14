(** Cut a sort codomain at an actual application. The WF premise is
    recovered from the operand proof and its physical code pays its height. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationDepth Require FromChild SymbolicRules.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOperationLeaves ArithmeticReadbackSortGrade ArithmeticTypedSourceContextOrigin
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning
 ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticCallCongruence ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation U:=(unary TSort).
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation rn:=rename_term.
Lemma sort_number G W R n g Z (raw:derives G(model W R(Succ W)))(sc:derives G(rr W R Scope[n;U g]))
 (use:forall J f i,mv G J f->derives J(rr(rn f W)(rn f R)Natural[rn f g;i])->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(par:=ArithmeticHereditaryNormalSetup.HereditaryNormalParameters W Zero Zero Zero R Zero Zero Zero).
 pose(number:=ArithmeticReadbackSortGrade.scoped G par n g raw sc).
 eapply ex_elim;[exact number|]. eapply(use _ S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right;apply here].
Qed.
Local Ltac moved m H nm:=pose proof(m _ H)as nm;rewrite fact_rename in nm;cbn[map]in nm.
Local Ltac room m H nm:=pose proof(m _ H)as nm;unfold Workspace.price in nm;cbn[rename_formula]in nm;
 rewrite !ArithmeticTermTowerBounds.iterate_rename in nm.
Theorem from_operand G W R Q S V H d D n u A p g out
 (raw:derives G(model W R(Succ W)))(target:derives G(model Q S(Succ Q)))(height:derives G(Depth.model V H))
 (rw:derives G(Le(Workspace.price W)Q))(dw:derives G(Le(Workspace.price(Workspace.price W))V))
 (dn:derives G(rr W R Natural[d;n]))(cx:derives G(rr W R Context[n;D]))
 (family:derives G(rr W R Scope[Succ n;U g]))(arg:derives G(rr W R Tree[p;tj d D u A]))
 (act:derives G(rr W R Substitute[Zero;u;U g;out])):
 derives G(MeasuredRow.pack Q S V H (tj d D out(U(nc 0)))(Succ p)).
Proof.
 pose(eq0:=ArithmeticOperationLeaves.substitution_sort_value G W R(Succ W) Zero u g out raw act).
 pose(wf:=ArithmeticTypedSourceContextOrigin.present G W R p ArithmeticTypedSourceContextOrigin.type_case d D (pair_term u A) raw arg).
 eapply(ArithmeticTypedSourceContextOrigin.with_found _ _ _ _ _ _ _ wf).
 intros J f y m yf yt;rewrite MeasuredRow.ren,ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ raw)as r1;rewrite model_rename in r1.
 moved m family sc;rewrite ArithmeticArgumentPruning.unary_rename in sc.
 eapply(sort_number _ _ _ _ _ _ r1 sc);intros C j i more number.
 rewrite MeasuredRow.ren,ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(more _ r1)as r2;rewrite model_rename in r2.
 pose proof(m _ target)as q1;rewrite model_rename in q1;pose proof(more _ q1)as q2;rewrite model_rename in q2.
 pose proof(m _ height)as v1;rewrite Depth.model_ren in v1;pose proof(more _ v1)as v2;rewrite Depth.model_ren in v2.
 room m rw rfee. room more rfee fee. room m dw dfee. room more dfee fee2.
 moved m dn dn1. moved more dn1 dn2. moved m cx cx1. moved more cx1 cx2.
 moved more yt wf2. unfold cj in wf2;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticCallSyntax.pair_rename in wf2.
 pose(a:=SymbolicRules.get[rn j(rn f d);rn j(rn f D);rn j(rn f n);Zero;rn j(rn f g);i;Zero;rn j y]).
 pose(rows:=FromChild.from_child C _ _ _ _ _ _ SymbolicRules.sort a r2 q2 v2 fee fee2 (dn2,(cx2,(number,tt)))wf2).
 pose(tree:=and_left _ _ _ rows).
 pose proof(m _ eq0)as e1;cbn[rename_formula]in e1;rewrite ArithmeticArgumentPruning.unary_rename in e1.
 pose proof(more _ e1)as e2;cbn[rename_formula]in e2;rewrite ArithmeticArgumentPruning.unary_rename in e2.
 eapply MeasuredRow.put;[eapply two_equal;[apply eq_reflexivity| |exact tree]|exact(and_right _ _ _ rows)|].
 - apply ArithmeticTypedSourceApplicationRules.tj_equal;try apply eq_reflexivity;exact(ArithmeticEquality.symmetry _ _ _ e2).
 - apply ArithmeticSuccessorDeductions.successor_monotone;exact(more _ yf).
Qed.
Print Assumptions from_operand.
