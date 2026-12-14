(** Keep the original formation witnesses on the marks selected by the
    six-rule derivation itself.  This also covers marks under lambdas. *)
From Equations Require Import Equations.
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRKernel.
From PTSrk Require Import Context Typing Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import Rank RedexRanks.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels.
From Pi1Limits Require Import FixedDegreeQuoteRanks FixedDegreeQuoteTyping GroundDegreeMarks GroundDegree GroundDegreeSkeleton.
Import DirectRKernel.Core.
Unset Implicit Arguments.

Lemma aligned_subject {n} (G:Ctx nat n) t m (lab:GroundDegreeMarks.labels G t m):
 tagged G t (ActiveLabels.subject m).
Proof. induction lab;cbn [ActiveLabels.subject];constructor;assumption. Qed.

Lemma materialize n G t T s (p:ty n G t T) (w:@wf nat RankSorts n G) (tag:tagged G t s):
 exists m,GroundDegreeMarks.labels G t m /\ ActiveLabels.subject m=s.
Proof.
 destruct(mark_original _ _ _ w p)as [m h].
 exists m;split;[exact h|exact(unique _ _ _ _ (aligned_subject _ _ _ h) _ tag)].
Qed.

Theorem marked_row n G t T (p:ty n G t T):forall D, @wf nat RankSorts n G->aligned G D->
 forall s v g,tagged G t s->tagged G T v->ty n G T (𝓤 g)->
 exists row:judgment D s v g,GroundDegreeMarks.labels G t (ActiveLabels.select row) /\
 (forall d,inside G t d->RankEstimate.maxRankLiteral t<=d->levels row<=d).
Proof.
 induction p;intros D wg alignment s v g ts tv formed.
 - dependent elimination ts;dependent elimination tv.
   rewrite (univ_grade _ _ _ _ formed);cbn in H;subst.
   exists(ax_sort D _);split;[constructor|intros d _ lit;exact lit].
 - dependent elimination ts;dependent elimination tv.
   rewrite(univ_grade _ _ _ _ formed),(same_rank _ _ _ _ _ t p1),(same_rank _ _ _ _ _ t0 p2).
   cbn in H;subst.
   destruct(materialize _ _ _ _ _ p1 wg t1)as [ma [ha <-]].
   destruct(materialize _ _ _ _ _ p2 (wf_cons _ wg p1)t2)as [mb [hb <-]].
   exists(ax_product D _ _ _ _);split;[apply at_product;eassumption|].
   intros d [cap _] lit;apply cap;exact(tPi p1 p2).
 - dependent elimination ts.
   match goal with |- exists _:judgment _ (variable ?idx) _ _, _ => destruct(alignment idx)as [key form] end;rewrite(unique _ _ _ _ tv _ key),(same_rank _ _ _ _ _ formed form).
   exists(ax_var D _);split;[constructor|intros;apply Nat.le_0_l].
 - dependent elimination ts;dependent elimination tv.
   rewrite(unique _ _ _ _ t5 _ t1),(pi_grade _ _ _ _ _ _ _ formed t t0).
   destruct(IHp2 _ (wf_cons _ wg t)(extended _ _ _ _ _ _ alignment t1 t)
                  _ _ _ t6 t2 t0)as [child [lab prices]].
   destruct(materialize _ _ _ _ _ p1 wg t1)as [ma [ha <-]].
   exists(intro_abs D _ _ _ _ _ child);cbn [ActiveLabels.select].
   split;[eapply at_lambda;eassumption|].
   intros d [cap [_ body]] lit;apply Nat.max_lub;[apply cap;exact(ex_intro _ _ (conj(tLam t p2)(tPi t t0)))|apply prices;[assumption|cbn [RankEstimate.maxRankLiteral] in lit;lia]].
 - dependent elimination ts.
   destruct(type_is_correct _ _ p1 wg)as [r product_form].
   destruct(choose _ _ _ _ product_form)as [P taggedP].
   pose proof taggedP as inv;dependent elimination inv.
   pose proof(pi_grade _ _ _ _ _ _ _ product_form t t0)as gr;subst r.
   destruct(IHp1 _ wg alignment _ _ _ t8 taggedP product_form)as [fn [left fncap]].
   destruct(IHp2 _ wg alignment _ _ _ t9 t1 t)as [arg [right argcap]].
   pose proof(beta_sub _ _ _ _ _ _ _ p2 t9 t2)as res.
   pose proof(substitution_lemma RankSorts _ _ _ _ t0 p2)as typed_res.
   rewrite(unique _ _ _ _ tv _ res),(same_rank _ _ _ _ _ formed typed_res).
   exists(elim_app D _ _ _ _ _ _ fn arg);split;[now constructor|].
   intros d [cap [ls rs]] lit;apply Nat.max_lub;[apply cap;eexists;split;[exact p1|exact(tPi t t0)]|].
   cbn [RankEstimate.maxRankLiteral] in lit;apply Nat.max_lub;[apply fncap|apply argcap];first [assumption|lia].
 - destruct(type_is_correct _ _ p1 wg)as [a form].
   destruct(choose _ _ _ _ form)as [A old].
   destruct(IHp1 _ wg alignment _ _ _ ts old form)as [row [lab price]].
   pose proof(type_stability _ _ _ _ _ form formed wg H)as eqsort.
   apply equiv_𝓤_inversion in eqsort;subst a.
   destruct(FixedDegreeQuoteReduction.coherent _ _ _ _ _ _ _ _ wg form formed H old tv)as [edge].
   exists(convert row edge);exact(conj lab price).
Qed.
Print Assumptions marked_row.
