(** Price repeatedly calling the existing funded shift service. Each call
    reads the preceding six width as its next source. The number of calls
    is external, and all width inequalities are original EA derivations. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticExponentLaws.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptArithmeticPass Require Workspace.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma fee G a(F:derives G(funded a)):derives G(Le(it 512(a 0))(a 10)).
Proof.
 pose(M:=base _ _ F).
 assert(lower:derives G(Le(a 0)(regs(a 0))))by(eapply transitive;[apply successor_right,reflexive|apply ArithmeticPairSquaring.lower]).
 change(derives G(Le(Workspace.price(Workspace.price(a 0)))(a 10))).
 eapply transitive;[apply ArithmeticTermTowerBounds.monotone; eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact lower|exact(shift_ctor_room _ _ M)]|exact(six_room _ _ M)].
Qed.
Theorem chain G (services:nat->nat->term) root (count:nat)
 (first:derives G(Le root(services 0 0)))
 (funds:forall i,i<count->derives G(funded(services i)))
 (link:forall i,i<count->derives G(Le(services i 10)(services(S i)0))):
 derives G(Le(it(count*512)root)(services count 0)).
Proof.
 induction count as [|n ih];[exact first|].
 change(derives G(Le(it(512+n*512)root)(services(S n)0))).
 rewrite ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[apply ArithmeticTermTowerBounds.monotone;apply ih;intros i h;first[apply funds;lia|apply link;lia]|].
 eapply transitive;[apply fee,funds;lia|apply link;lia].
Qed.
(** For any proposed EA term envelope, a fixed finite number of service
    calls already exceeds it when every parameter is bounded by the seed. *)
Theorem exceeds_term G services root price (values:nat->term) count
 (height:ArithmeticTermTowerBounds.height price<count*512)
 (inputs:forall i,derives G(Le(values i)root))
 (first:derives G(Le root(services 0 0)))
 (funds:forall i,i<count->derives G(funded(services i)))
 (link:forall i,i<count->derives G(Le(services i 10)(services(S i)0))):
 derives G(Le(Succ(subst_term values price))(services count 0)).
Proof.
 pose(h:=ArithmeticTermTowerBounds.height price).
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact(ArithmeticTermTowerBounds.expression_bound _ _ _ _ inputs)|].
 eapply transitive;[apply ArithmeticExponentLaws.lower|].
 eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone(S h)(count*512)height)|exact(chain G services root count first funds link)].
Qed.
Print Assumptions fee.
Print Assumptions chain.
Print Assumptions exceeds_term.
