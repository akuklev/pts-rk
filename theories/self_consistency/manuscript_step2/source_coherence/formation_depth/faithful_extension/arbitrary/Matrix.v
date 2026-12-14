(** Keep the two physical halving witnesses when the matrix opens the cut
    segment and reads its starting digit. *)
From Stdlib Require Import List.
From ManuscriptPassSize Require TraceRoot TraceWindow RankWindow RankReserve.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCutTreeBudget ArithmeticTypedSourceTreeViews
 ArithmeticCheckerArithmetization ArithmeticDoubleTowerDomain ArithmeticDomainSyntax ArithmeticFundedSourceTrees
 ArithmeticHalvingDeductions ArithmeticTowerSyntax ArithmeticTraceCutWorkspace ArithmeticTowerRowSyntax ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation half:=ArithmeticHalvingDeductions.half.
Definition quarters (e:env):=And(half(e 0)(e 11))(half(e 11)(e 15)).
Definition layout W R p c t l H M b T i v :env:=
 fun j=>nth j[W;R;Zero;Zero;Zero;Zero;Zero;p;c;t;l;H;M;b;T;i;v]Zero.

Local Lemma at_segment G W R p c t l H M b T Z (raw:derives G(model W R(Succ W)))
 (root:derives G(ArithmeticTypedSourceTreeViews.root_point W R p c t l))
 (trace:derives G(Le(Add p p)W))(high:derives G(half W H))(sg:derives G(ArithmeticTowerSyntax.segment H M b T))
 (use:forall J f,mv G J f->forall i v,let e:=layout(rn f W)(rn f R)(rn f p)(rn f c)(rn f t)(rn f l)
   (rn f H)(rn f M)(rn f b)(rn f T)i v in derives J(PriorOccurrence.frame e)->derives J(quarters e)->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(RankWindow.with_half G H);intros J f m i low.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ root)as point;rewrite ArithmeticTypedSourceTreeViews.root_point_rename in point.
 pose proof(m _ sg)as segment;rewrite ArithmeticTowerRowSyntax.segment_rename in segment.
 eapply(RankWindow.read J _ _ _ _ _ _ _ i _ segment);[eapply RankReserve.positions;[exact src|exact point|exact(m _ trace)|exact(m _ high)|exact low]|].
 intros I g u v field;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I _ (fun A h=>ltac:(rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(u _ (m _ h))))(rn g i)v).
 - apply and_intro;[pose proof(u _ src)as s;rewrite model_rename in s;change(derives I(model(rn g(rn f W))(rn g(rn f R))(Succ(rn g(rn f W)))))in s;rewrite !rename_term_comp in s;exact s|].
   apply and_intro;[pose proof(u _ point)as s;rewrite ArithmeticTypedSourceTreeViews.root_point_rename,!rename_term_comp in s;exact s|
   rewrite !rename_term_comp in field;exact field].
 - apply and_intro;[pose proof(u _ (m _ high))as h;rewrite ArithmeticDomainSyntax.rename_formula_comp in h;exact h|].
   change(derives I(half(rn (fun n=>g(f n))H)(rn g i))).
   rewrite <-rename_term_comp;exact(u _ low).
Qed.

Theorem from_matrix G Z (cut:derives G(ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0))
 (accepted:derives G(embed ArithmeticCheckerArithmetization.A))
 (use:forall J f,mv G J f->forall e:env,e 0=rn f(Var 0)->e 7=rn f(Var 1)->
    derives J(PriorOccurrence.frame e)->derives J(quarters e)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(bound:=ArithmeticTraceCutWorkspace.trace_bound _ accepted).
 eapply TraceRoot.with_root;[exact(ArithmeticFundedSourceTrees.actual _ cut accepted)|].
 intros J f m R c t l raw root funds.
 eapply TraceWindow.open_segment;[exact funds|]. intros I g u H M b T high sg _.
 pose proof(u _ raw)as r;rewrite model_rename in r.
 pose proof(u _ root)as p;rewrite ArithmeticTypedSourceTreeViews.root_point_rename in p.
 eapply(at_segment _ _ _ _ _ _ _ _ _ _ _ _ r p (u _ (m _ bound))high sg).
 intros L j n i v e frame halves;rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 eapply(use L (fun k=>j(g(f k))) _ e eq_refl eq_refl frame halves).
 Unshelve. intros A a;pose proof(n _ (u _ (m _ a)))as h;rewrite !ArithmeticDomainSyntax.rename_formula_comp in h;exact h.
Qed.
Print Assumptions from_matrix.
