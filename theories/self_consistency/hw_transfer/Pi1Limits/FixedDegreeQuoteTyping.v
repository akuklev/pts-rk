(** Decorate arbitrary original RankSorts derivations before quoting a fixed
    closed argument. The context records the actual ranks of declarations. *)
From Equations Require Import Equations.
From Pi1Limits Require Import FixedDegreeQuoteRanks FixedDegreeQuoteReduction.
From Pi1Limits Require FixedDegreeQuote.

Definition aligned {n} (G:Ctx nat n) (D:telescope n) := forall i,
 tagged G (Context.index G i) (lookup D i) /\
 ty n G (Context.index G i) (𝓤 (grade D i)).

Lemma extended n (G:Ctx nat n) D A s a :
 aligned G D -> tagged G A s -> ty n G A (𝓤 a) -> aligned (G & A)(extend D s a).
Proof.
 intros old tag ann i;dependent elimination i as [fzero|fsucc i];cbn [Context.index ctx_top ctx_pred lookup grade fin_match].
 - split;[eapply FixedDegreeQuoteRanks.renamed;[exact tag|apply typed_ren_shift]|exact(weakening RankSorts _ _ A ann)].
 - destruct (old i) as [prev form];split;
   [eapply FixedDegreeQuoteRanks.renamed;[exact prev|apply typed_ren_shift]|exact(weakening RankSorts _ _ A form)].
Qed.

Lemma univ_grade n G a g : ty n G (𝓤 a)(𝓤 g) -> g=0.
Proof. intro p;eapply same_rank;[exact p|apply typ_𝓤;reflexivity]. Qed.

Lemma pi_grade n G A B a b g : ty n G (Π A B)(𝓤 g) ->
 ty n G A (𝓤 a) -> ty (S n) (G & A) B (𝓤 b) -> g=rank a b.
Proof. intros form ann fam;eapply same_rank;[exact form|eapply typ_Π;[exact ann|exact fam|reflexivity]]. Qed.

Theorem elaborate n G t T (p:ty n G t T) : forall D, @wf nat RankSorts n G -> aligned G D ->
 forall s v g, tagged G t s -> tagged G T v -> ty n G T (𝓤 g) -> inhabited(judgment D s v g).
Proof.
 induction p;intros D wg aligned0 s v g ts tv formed.
 - dependent elimination ts;dependent elimination tv.
   subst g || rewrite (univ_grade _ _ _ _ formed).
   cbn in H;subst;constructor;apply ax_sort.
 - dependent elimination ts;dependent elimination tv.
   rewrite (univ_grade _ _ _ _ formed).
   rewrite (same_rank _ _ _ _ _ t p1),(same_rank _ _ _ _ _ t0 p2).
   cbn in H;subst;constructor;apply ax_product.
 - dependent elimination ts.
   match goal with |- inhabited (judgment _ (variable ?idx) _ _) => destruct (aligned0 idx) as [key val] end.
   rewrite (unique _ _ _ _ tv _ key),(same_rank _ _ _ _ _ formed val).
   constructor;apply ax_var.
 - dependent elimination ts;dependent elimination tv.
   rewrite (unique _ _ _ _ t5 _ t1),(pi_grade _ _ _ _ _ _ _ formed t t0).
   destruct (IHp2 _ (wf_cons _ wg t) (extended _ _ _ _ _ _ aligned0 t1 t)
                  _ _ _ t6 t2 t0) as [child].
   constructor;apply intro_abs,child.
 - dependent elimination ts.
   destruct (type_is_correct _ _ p1 wg) as [r product_form].
   destruct (choose _ _ _ _ product_form) as [P taggedP].
   pose proof taggedP as inv;dependent elimination inv.
   pose proof (pi_grade _ _ _ _ _ _ _ product_form t t0) as gr;subst r.
   destruct (IHp1 _ wg aligned0 _ _ _ t8 taggedP product_form) as [fn].
   destruct (IHp2 _ wg aligned0 _ _ _ t9 t1 t) as [arg].
   pose proof (beta_sub _ _ _ _ _ _ _ p2 t9 t2) as res.
   pose proof (substitution_lemma RankSorts _ _ _ _ t0 p2) as typed_res.
   rewrite (unique _ _ _ _ tv _ res),(same_rank _ _ _ _ _ formed typed_res).
   constructor;eapply elim_app;eassumption.
 - destruct (type_is_correct _ _ p1 wg) as [a form].
   destruct (choose _ _ _ _ form) as [A old].
   destruct (IHp1 _ wg aligned0 _ _ _ ts old form) as [row].
   pose proof (type_stability _ _ _ _ _ form formed wg H) as eqsort.
   apply equiv_𝓤_inversion in eqsort;subst a.
   destruct (coherent _ _ _ _ _ _ _ _ wg form formed H old tv) as [edge].
   constructor;exact(convert row edge).
Qed.

Theorem closed_argument t T (p:ty 0 ε t T) : inhabited(FixedDegreeQuote.argument t T).
Proof.
 pose proof (@wf_empty nat RankSorts) as w.
 destruct (type_is_correct _ _ p w) as [g formed].
 destruct (choose _ _ _ _ p) as [s subject],(choose _ _ _ _ formed) as [v classifier].
 destruct (elaborate _ _ _ _ p empty w (fun i=>match i with end) s v g subject classifier formed) as [row].
 constructor;exact(FixedDegreeQuote.Build_argument _ _ s v g
    (original _ _ _ _ subject)(original _ _ _ _ classifier)row).
Qed.

Print Assumptions elaborate.
Print Assumptions closed_argument.
