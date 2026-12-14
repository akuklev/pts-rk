(** Recover scope at a physical operand digit from the history itself. The
    named destination pays only for the digit and its context depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticProjectedRawInput ArithmeticParallelPassObservation
 ArithmeticFusedMarkedOperandHistory ArithmeticGuardedHistoryScope ArithmeticObservedPassScope ArithmeticModelCarrier ArithmeticScopePolynomialRecovery
 ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice ArithmeticDigitBounds ArithmeticAdditionCancellation.
Module ArithmeticFusedPhysicalDigitScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation cost:=ArithmeticObservedPassScope.cost. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Definition fee x:=ArithmeticScopePolynomialRecovery.capacity(ArithmeticScopeCarrier.scope_limit x).
Lemma fee_sub x f:subst_term f(fee x)=fee(subst_term f x).
Proof. unfold fee;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma fee_ren x f:rn f(fee x)=fee(rn f x).
Proof. unfold fee;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Theorem in_model G W R q n x end0 len word index y v
 (mr:derives G(model W R(Succ W)))(fq:derives G(frame q))(sx:sc G n x)(position:derives G(pos q n x end0 len word index y))
 (nn:derives G(Le n v))(yy:derives G(Le y v))(room:derives G(Le(fee v)W)):derives G(fact R(Succ W)Scope[n;y]).
Proof.
 destruct sx as [B [S0 [ms src]]]. pose(C:=Add B(cost q)).
 eapply(ArithmeticProjectedRawInput.fresh G C);intros J f T m mt;rewrite fact_rename.
 pose(q1:=ren f q). pose(large:=m _ (ArithmeticAdditionCancellation.extend_right G B(cost q))).
 pose proof(m _ (ArithmeticDigitBounds.extend_left G B(cost q))) as paid;change(derives J(Le(rn f(cost q))(rn f C)))in paid;rewrite ArithmeticObservedPassScope.cost_ren in paid.
 pose proof(m _ position)as p;rewrite ArithmeticFusedMarkedOperandHistory.position_ren in p.
 pose(start:=ArithmeticModelCarrier.original_fact J(rn f B)(rn f C)(rn f S0)T Scope[rn f n;rn f x]large ltac:(lift m ms model_rename)mt ltac:(lift m src fact_rename)).
 pose(scope:=ArithmeticGuardedHistoryScope.at_digit J q1(rn f C)T(rn f n)(rn f x)(rn f end0)(rn f len)(rn f word)(rn f index)(rn f y)
 ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename)mt paid start(and_left _ _ _ p)(and_left _ _ _ (and_right _ _ _ p))(and_right _ _ _ (and_right _ _ _ p))).
 eapply(ArithmeticScopePolynomialRecovery.from_fields J(rn f C)T(rn f W)(rn f R)(rn f v));[exact mt|lift m mr model_rename| |exact scope|exact(m _ nn)|exact(m _ yy)].
 pose proof(m _ room)as budget;cbn[rename_formula]in budget;rewrite fee_ren in budget;exact budget.
Qed.
Local Opaque iterate.
Theorem at_price G M q n x end0 len word index y v
 (mm:derives G(conditions M))(fq:derives G(frame q))(sx:sc G n x)(position:derives G(pos q n x end0 len word index y))
 (nn:derives G(Le n(iterate 652 v)))(yy:derives G(Le y(iterate 652 v)))(bs:derives G(Le(iterate 3413 v)(syntax_bound M))):sc G n y.
Proof.
 exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|].
 eapply(in_model G _ _ q n x end0 len word index y(iterate 652 v)(original_model _ _ mm)fq sx position nn yy).
 pose(k:=height(fee(Var 0))).
 eapply transitive;[apply(ArithmeticFusedZeroBinderPrice.one fee k fee_sub eq_refl);apply reflexive|].
 rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);apply PeanoNat.Nat.leb_le;vm_compute;reflexivity|exact bs].
Qed.
End ArithmeticFusedPhysicalDigitScope.
Print Assumptions ArithmeticFusedPhysicalDigitScope.at_price.
