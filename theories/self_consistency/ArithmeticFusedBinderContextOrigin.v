(** Original retained sites and subsequent typing binders keep the same
    concrete prefix of annotated declarations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourceLeafPackets ArithmeticAuxiliaryTypingConstructors ArithmeticCallBounds ArithmeticFusedBinderContextPath
 ArithmeticFusedSymbolicOffsetDeclaration ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicPathInvariant
 ArithmeticFusedSymbolicPathPrices ArithmeticFusedSymbolicOffsetTemplate ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorEquality
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticParallelPassObservation ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticFactTransport.
Module ArithmeticFusedBinderContextOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation path:=ArithmeticFusedBinderContextPath.path.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value. Local Abbreviation slots:=ArithmeticFusedSymbolicPathPrices.slots.
Local Abbreviation hit:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Definition route Q n0 E n k C:=Imp(Le k n)(Imp(wf Q(Succ n)C)(path(normal_bound Q)n0 E n k C)).
Lemma route_ren Q n0 E n k C f:rename_formula f(route Q n0 E n k C)=route(rename_parameters f Q)(rn f n0)(rn f E)(rn f n)(rn f k)(rn f C).
Proof. unfold route,wf;cbn[rename_formula];rewrite ArithmeticNormalizedFacts.fact_rename,ArithmeticFusedBinderContextPath.path_ren;reflexivity. Qed.
Lemma route_sub Q n0 E n k C f:subst_formula f(route Q n0 E n k C)=route(subst_parameters f Q)(st f n0)(st f E)(st f n)(st f k)(st f C).
Proof. unfold route,wf,ArithmeticNormalizedFacts.fact;cbn[subst_formula];rewrite fact_subst,ArithmeticFusedBinderContextPath.path_sub;reflexivity. Qed.
Lemma route_bounded Q n0 E n k C:bounded(route Q n0 E n k C).
Proof. apply bounded_imp;[constructor|apply bounded_imp;[apply fact_bounded|apply ArithmeticFusedBinderContextPath.bounded_path]]. Qed.
Definition template m Q n0 E i j c:=route(up_parameters m Q)(up m n0)(up m E)(Var i)(Var j)(Var c).
Lemma eval m Q n0 E i j c f s (hi:i<m)(hj:j<m)(hc:c<m):val m(template m Q n0 E i j c)(rr f Var)s=route(rename_parameters f Q)(rn f n0)(rn f E)(s i)(s j)(s c).
Proof. unfold val,template;rewrite route_sub,ArithmeticFusedSymbolicOffsetTemplate.original,!ArithmeticFusedSymbolicOffsetTemplate.tail;cbn[subst_term];
 unfold ArithmeticFusedSymbolicVectorClock.assignment;
 rewrite (proj2(Nat.ltb_lt _ _)hi),(proj2(Nat.ltb_lt _ _)hj),(proj2(Nat.ltb_lt _ _)hc);reflexivity. Qed.
Lemma eval0 m Q n0 E i j c s (hi:i<m)(hj:j<m)(hc:c<m):val m(template m Q n0 E i j c)Var s=route Q n0 E(s i)(s j)(s c).
Proof. pose proof(eval m Q n0 E i j c(fun i=>i)s hi hj hc)as h.
 assert(eqQ:rename_parameters(fun i=>i)Q=Q)by(unfold rename_parameters;rewrite <-(map_parameters_identity Q) at 2;apply map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 rewrite eqQ,!ArithmeticClauseRenaming.term_identity in h;exact h. Qed.
Lemma move G Q n0 E n k C z j D (en:derives G(Eq n z))(ek:derives G(Eq k j))(ec:derives G(Eq C D))(old:derives G(route Q n0 E n k C)):derives G(route Q n0 E z j D).
Proof.
 pose(a:=ArithmeticFusedBinderContextPath.slots n k C). pose(b:=ArithmeticFusedBinderContextPath.slots z j D).
 change(derives G(route Q n0 E(b 0)(b 1)(b 2))). rewrite <-(eval0 3 Q n0 E 0 1 2 b)by lia.
 eapply(ArithmeticFusedSymbolicVectorEquality.transport G 3 _ Var a b);[intros [|[|[|i]]] hi;try lia;assumption|rewrite eval0 by lia;exact old].
Qed.
Definition initial G Q n C:derives G(route Q n C n Zero C).
Proof.
 do 2 apply imp_intro;match goal with |-derives (?H::?B) _=>pose(w:=here B H)end.
 pose(sz:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ (normal_bound Q)(normal_table Q) ArithmeticNormalizedProgram.Wf[Succ n;C]1 w).
 apply ArithmeticFusedBinderContextPath.initial;[apply ArithmeticCallBounds.forget_successor;exact(ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Wf[Succ n;C]0 w)|exact sz].
Qed.
Theorem extend G Q n0 E n k C a (mq:derives G(conditions Q))(old:derives G(route Q n0 E n k C)):derives G(route Q n0 E(Succ n)(Succ k)(xt C a)).
Proof.
 do 2 apply imp_intro.
 match goal with |-derives (?H::?V::?J) _=>pose(w:=here (V::J) H);pose(cut:=under _ H _ (here J V));pose(B:=H::V::J);pose(lift:=fun Z(h:derives G Z)=>under _ H _ (under _ V _ h)) end.
 pose(sz:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field B (normal_bound Q)(normal_table Q) ArithmeticNormalizedProgram.Wf[Succ(Succ n);xt C a]).
 pose(bn:=ArithmeticCallBounds.forget_successor _ _ _ (sz 0 w)).
 pose(bk:=transitive _ _ _ _ cut bn).
 pose(before:=imp_elim _ _ _ (lift _ old)(ArithmeticDiscreteOrder.reflects _ _ _ cut)).
 eapply(ArithmeticFusedSymbolicOffsetDeclaration.open0 B Q(Succ n)C a _ (lift _ mq)w).
 intros J f c cv m parent _ _;rewrite ArithmeticFusedBinderContextPath.path_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ before)as pr;change (derives J(rename_formula f(Imp(wf Q(Succ n)C)(path(normal_bound Q)n0 E n k C))))in pr;unfold wf in pr;cbn[rename_formula]in pr;rewrite ArithmeticNormalizedFacts.fact_rename,ArithmeticFusedBinderContextPath.path_ren in pr.
 eapply ArithmeticFusedBinderContextPath.extend;[exact(imp_elim _ _ _ pr parent)|exact(m _ bn)|exact(m _ bk)|].
 pose proof(m _ (sz 1 w))as sc;cbn [rename_formula nth]in sc;rewrite ArithmeticBinaryConstructors.binary_rename in sc;exact sc.
Qed.
Lemma anchor G Q n0 E n1 D n k C (en:derives G(Eq n0 n1))(ec:derives G(Eq E D))(old:derives G(route Q n0 E n k C)):derives G(route Q n1 D n k C).
Proof.
 pose proof(eq_subst G n0 n1(route(rename_parameters S Q)(Var 0)(shift_term E)(shift_term n)(shift_term k)(shift_term C)))as a.
 pose proof(eq_subst G E D(route(rename_parameters S Q)(shift_term n1)(Var 0)(shift_term n)(shift_term k)(shift_term C)))as b.
 unfold inst in a,b;rewrite !route_sub,!parameters_inst,!instantiate_shift_term in a,b;exact(b ec(a en old)).
Qed.
Theorem retained G Q p q root D0 s D (mq:derives G(conditions Q))(zero0:derives G(Eq(root 2)Zero))(walk:derives G(hit Q p q(vertex root D0)s D)):
 derives G(route Q(root 0)(root 1)(s 0)(s 2)(s 1)).
Proof.
 change(derives G(route Q(root 0)(root 1)(slots D s 1)(slots D s 3)(slots D s 2))).
 rewrite <-(eval0 18 Q(root 0)(root 1)1 3 2(slots D s))by lia.
 eapply(ArithmeticFusedSymbolicPathInvariant.travel G Q p q root D0 s D(template 18 Q(root 0)(root 1)1 3 2)Var).
 - apply route_bounded.
 - rewrite eval0 by lia;exact(move _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ zero0)(eq_reflexivity _ _)(initial G Q(root 0)(root 1))).
 - exact walk.
 - intros J f z E a v m _ edge before;rewrite eval in before|-* by lia.
   pose(link:=and_right _ _ _ edge).
   eapply move;[apply symmetry;field link|apply symmetry;field link|apply symmetry;field link|].
   eapply extend;[pose proof(m _ mq)as mm;rewrite conditions_rename in mm;exact mm|exact before].
Qed.
End ArithmeticFusedBinderContextOrigin.
Print Assumptions ArithmeticFusedBinderContextOrigin.retained.
