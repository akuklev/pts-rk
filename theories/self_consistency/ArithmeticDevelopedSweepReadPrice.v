(** Charge a complete parallel sweep by the depth of its elementary price
    expression. Above two exponentials, a sum or product of two bounded
    inputs costs a single additional exponential. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticExponentLaws
 ArithmeticTermTowerBounds ArithmeticNeutralTraceReadback ArithmeticGreedyResidualReadback ArithmeticConstructedStandardReadbackSyntax
 ArithmeticNeutralSquarePrice ArithmeticGreedyReadbackPrice ArithmeticHereditaryNormalSetup ArithmeticGreedyLocalPrice ArithmeticFusedZeroBinderPrice ArithmeticTypedModelSyntax ArithmeticGreedyBoundedEndpoint ArithmeticSourceModelWitnesses ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay ArithmeticParallelPassBounds.
Module ArithmeticDevelopedSweepReadPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation it:=iterate.
Definition sum G t : derives G (Le (Add (Exp t) (Exp t)) (Exp (Exp t))).
Proof.
 eapply left_equality;[apply arithmetic,exponent_successor|apply ArithmeticExponentLaws.monotone,ArithmeticExponentLaws.lower].
Qed.
Definition product G t : derives G (Le (Mul (Exp (Exp t)) (Exp (Exp t))) (Exp (Exp (Exp t)))).
Proof.
 eapply left_equality;[apply ArithmeticExponentLaws.sum|apply ArithmeticExponentLaws.monotone,sum].
Qed.
Fixpoint depth (weights:nat->nat) t:=match t with
 | Var i => weights i
 | Zero => 0
 | Exp x | Succ x => S (depth weights x)
 | Add x y | Mul x y => S (Nat.max (depth weights x) (depth weights y))
 end.
Lemma extra k B : it k (Exp (Exp B)) = Exp (Exp (it k B)).
Proof. induction k;cbn [iterate];congruence. Qed.
Lemma expression t weights G s B (inputs:forall i,derives G(Le(s i)(it(weights i)(Exp(Exp B))))):
 derives G(Le(subst_term s t)(it(depth weights t)(Exp(Exp B)))).
Proof.
 induction t;cbn [depth subst_term iterate].
 - apply inputs.
 - apply zero.
 - eapply transitive;[exact(ArithmeticSuccessorDeductions.successor_monotone _ _ _ IHt)|apply ArithmeticExponentLaws.lower].
 - pose(k:=Nat.max(depth weights t1)(depth weights t2)).
   assert(l:derives G(Le(subst_term s t1)(it k(Exp(Exp B)))))by(eapply transitive;[exact IHt1|apply height_monotone,Nat.le_max_l]).
   assert(r:derives G(Le(subst_term s t2)(it k(Exp(Exp B)))))by(eapply transitive;[exact IHt2|apply height_monotone,Nat.le_max_r]).
   eapply transitive;[exact(ArithmeticAdditionOrder.monotone _ _ _ _ _ l r)|fold k;rewrite extra;apply sum].
 - pose(k:=Nat.max(depth weights t1)(depth weights t2)).
   assert(l:derives G(Le(subst_term s t1)(it k(Exp(Exp B)))))by(eapply transitive;[exact IHt1|apply height_monotone,Nat.le_max_l]).
   assert(r:derives G(Le(subst_term s t2)(it k(Exp(Exp B)))))by(eapply transitive;[exact IHt2|apply height_monotone,Nat.le_max_r]).
   eapply transitive;[exact(ArithmeticProductComparison.monotone _ _ _ _ _ l r)|fold k;rewrite extra;apply product].
 - apply ArithmeticExponentLaws.monotone;exact IHt.
Qed.
Definition flat (_:nat):=0.
Definition heights i:=nth i [454;387;447;409;520;520;179;454] 0.
Lemma trace_depth: depth heights ArithmeticNeutralTraceReadback.template=732. Proof. vm_compute;reflexivity. Qed.
Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation bill:=ArithmeticNeutralTraceReadback.budget.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation pay:=ArithmeticNeutralSquarePrice.paid.
Local Opaque iterate.
Lemma unary_price (f:term->term) k (act:forall x s,subst_term s(f x)=f(subst_term s x))
 (measure:depth flat(f(Var 0))=k) G x v (fit:derives G(Le x(it 734 v))):
 derives G(Le(f x)(it(k+734)v)).
Proof.
 pose(h:=expression (f(Var 0)) flat G (fun _=>x)(it 732 v)(fun _=>fit)).
 rewrite act,measure in h;rewrite iterate_add;exact h.
Qed.
Theorem fee G v p n z r (B:=it 155 v)(q:=sh B p)
 (nn:derives G(Le n(it 179 v)))(zz:derives G(Le z(it 179 v)))(len:derives G(Le r(q 0))):
 derives G(pay(bill q n z r v)(it 850 v)).
Proof.
 pose(tiny:=ArithmeticGreedyBoundedEndpoint.seed n z).
 assert(seed:derives G(Le tiny(it 264 v))).
 { rewrite(iterate_add 85 179);apply(ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticGreedyLocalPrice.seed_sub ArithmeticGreedyLocalPrice.seed_height);assumption. }
 pose(cc:=ArithmeticSourceModelWitnesses.carriers _ _ _ seed);rewrite <-(iterate_add 256 264) in cc.
 pose(graph:=ArithmeticTypedSourceSuperReplayHeight.graph G B).
 pose(raw:=ArithmeticTypedSourceSuperReplayHeight.syntax G B).
 pose(forms:=ArithmeticTypedSourceGreedyReplay.forms_price G B).
 unfold B in graph,raw,forms;rewrite <-iterate_add in graph,raw,forms.
 pose(P:=ArithmeticTypedModelSyntax.instance tiny Zero Zero Zero Zero).
 pose(xs:=[q 0;q 2;q 4;it 409 v;syntax_bound P;normal_bound P;n;r]).
 assert(grow:forall k,derives G(Le(it k v)(it k(Exp(Exp v)))))by(intro k;apply monotone;exact(increasing 2 G v)).
 assert(fields:forall i,derives G(Le(nth i xs Zero)(it(heights i)(Exp(Exp v))))).
 { intros [|[|[|[|[|[|[|[|i]]]]]]]];unfold heights,xs;cbn [nth].
   all:eapply transitive;[|apply grow].
   - exact graph. - exact raw. - exact forms. - apply reflexive.
   - exact(and_left _ _ _ cc). - exact(and_right _ _ _ cc). - exact nn. - eapply transitive;[exact len|exact graph].
   - destruct i;apply zero. }
 pose(h:=expression ArithmeticNeutralTraceReadback.template heights G (fun i=>nth i xs Zero)v fields).
 rewrite trace_depth in h;unfold ArithmeticNeutralTraceReadback.template in h;rewrite ArithmeticNeutralTraceReadback.budget_sub in h.
 assert(cost:derives G(Le(bill q n z r v)(it 734 v)))by exact h.
 apply and_intro.
 - eapply transitive;[apply(unary_price sx 44 ArithmeticConstructedStandardReadbackSyntax.syntax_bound_subst ltac:(vm_compute;reflexivity) _ _ _ cost)|apply(height_monotone _ 850);lia].
 - eapply transitive;[apply(unary_price nx 77 ArithmeticConstructedStandardReadbackSyntax.normal_bound_subst ltac:(vm_compute;reflexivity) _ _ _ cost)|apply(height_monotone _ 850);lia].
Qed.
End ArithmeticDevelopedSweepReadPrice.
Print Assumptions ArithmeticDevelopedSweepReadPrice.fee.
