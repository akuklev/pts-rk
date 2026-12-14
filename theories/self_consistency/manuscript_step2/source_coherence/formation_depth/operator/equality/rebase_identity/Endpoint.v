(** Both original fields use the same checker and the same index. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptRebaseIdentity Require Field Space.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalModelExistence ArithmeticSourceModelWitnesses
 ArithmeticNumericConstructors ArithmeticNaturalHeadRecovery ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticPairSquaring ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation row W R := (fact R(Succ W)).
Local Abbreviation rel := ArithmeticSourceModelWitnesses.extends.
Definition pair W R n k i x T := And(Field.result W R n k i x)(Field.result W R n k i T).
Lemma pair_ren W R n k i x T f:rename_formula f(pair W R n k i x T)=
 pair(rn f W)(rn f R)(rn f n)(rn f k)(rn f i)(rn f x)(rn f T).
Proof. unfold pair;cbn [rename_formula];rewrite !Field.result_ren;reflexivity. Qed.
Lemma bounded_pair W R n k i x T:bounded(pair W R n k i x T).
Proof. apply bounded_and;apply Field.bounded_result. Qed.

Section Produce.
Context {G z O F W R n k i x T}
 (src:derives G(model O F(Succ O)))(dst:derives G(model W R(Succ W)))
 (room:derives G(Le(Space.price z)W))
 (dn:derives G(Le n z))(ix:derives G(Le i z))(xx:derives G(Le x z))(tt:derives G(Le T z))
 (inside:derives G(Le(Succ k)n))
 (xs:derives G(row O F Scope[n;x]))(ts:derives G(row O F Scope[n;T])).

Local Lemma install
 (get:forall J f,rel G J f->forall P,derives J(model (Space.middle(rn f z))P(Succ(Space.middle(rn f z))))->
 derives J(row (Space.middle(rn f z)) P Natural[rn f i;rn f k])):
 derives G(pair W R n k i x T).
Proof.
 eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G(Space.middle z)(Succ(Space.middle z)))|].
 unfold shift_formula;rewrite pair_ren.
 match goal with |-derives (?b::?gg) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G b);pose(p:=here gg b)end.
 pose proof(and_right _ _ _ p)as mid;unfold shift_term in mid;cbn [rename_term]in mid.
 unfold Space.middle in mid;rewrite ArithmeticTermTowerBounds.iterate_rename in mid.
 pose(num:=get _ S m(Var 0)mid).
 pose proof(m _ src)as old;pose proof(m _ dst)as new;rewrite model_rename in old,new.
 pose proof(m _ room)as fee;cbn[rename_formula]in fee;unfold Space.price in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 pose proof(m _ xs)as xsc;pose proof(m _ ts)as tsc;rewrite fact_rename in xsc,tsc.
 apply and_intro;eapply Field.in_model;[exact old|exact new|exact mid|exact fee|exact(m _ dn)|exact(m _ xx)|exact(m _ ix)|exact(m _ inside)|exact num|exact xsc
 |exact old|exact new|exact mid|exact fee|exact(m _ dn)|exact(m _ tt)|exact(m _ ix)|exact(m _ inside)|exact num|exact tsc].
Qed.

Theorem crossed (actual:derives G(row O F Natural[i;k])):derives G(pair W R n k i x T).
Proof.
 apply install;intros J f m P raw.
 pose proof(m _ actual)as num;rewrite fact_rename in num.
 pose proof(m _ src)as old;rewrite model_rename in old.
 pose(b:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ inside)dn).
 pose(addr:=Space.cost J(invoke Natural[Var 0;Var 1])(Field.two(rn f i)(rn f k))(rn f z)
 ltac:(vm_compute;lia)(Field.bounds _ _ _ _ (m _ ix)(m _ b))).
 exact(ArithmeticNaturalHeadRecovery.recover _ _ _ _ _ _ _ old raw num addr).
Qed.
End Produce.

Theorem newest G z O F W R n x T (src:derives G(model O F(Succ O)))(dst:derives G(model W R(Succ W)))
 (room:derives G(Le(Space.price z)W))
 (dn:derives G(Le(Succ n)z))(xx:derives G(Le x z))(tt:derives G(Le T z))
 (xs:derives G(row O F Scope[Succ n;x]))(ts:derives G(row O F Scope[Succ n;T])):
 derives G(pair W R(Succ n)Zero(nc 0)x T).
Proof.
 apply(install src dst room dn(zero _ _)xx tt(ArithmeticSuccessorDeductions.successor_monotone _ _ _(zero G n))xs ts).
 intros J f m P raw.
 exact(ArithmeticNumericConstructors.zero _ _ _ raw(Space.cost J(invoke Natural[Zero;Zero])
 (fun _=>Zero)(rn f z)ltac:(vm_compute;lia)(fun _=>zero _ _))).
Qed.

Theorem read G W R n k i x T Z (p:derives G(pair W R n k i x T))
 (use:forall J f,rel G J f->forall y U,
 derives J(Le y(ArithmeticPairSquaring.square(rn f x)))->
 derives J(Le U(ArithmeticPairSquaring.square(rn f T)))->
 derives J(Field.rows(rn f W)(rn f R)(rn f n)(rn f k)(rn f i)(rn f x)y)->
 derives J(Field.rows(rn f W)(rn f R)(rn f n)(rn f k)(rn f i)(rn f T)U)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Field.read _ _ _ _ _ _ _ Z(and_left _ _ _ p));intros I f m y yfit yr.
 pose proof(m _ (and_right _ _ _ p))as tp;rewrite Field.result_ren in tp.
 eapply(Field.read _ _ _ _ _ _ _ _(tp));intros J g v U Ufit Ur.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(v _ yr)as yr';rewrite Field.rows_ren in yr'.
 pose proof(v _ yfit)as yf;cbn[rename_formula]in yf.
 eapply(use _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m v)(rn g y)U);
 unfold ArithmeticPairSquaring.square in *;cbn[rename_term]in *;rewrite ?ArithmeticEquality.rename_term_comp in *;assumption.
Qed.
Print Assumptions crossed.
Print Assumptions newest.
Print Assumptions read.
