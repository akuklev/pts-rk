(** A literal closed predicate-language denial with an ordinary EA decoding
    theorem.  The proof-system-specific inputs concern a single rank and
    the rank-zero checker. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories Hilbert HSetSemantics RelationalInterpretation
 SuperexponentialCut EAInterpretation EARelationalSemantics EARelationalModelLaws
 SumRelationalSemantics EASumSemantics EACutSumSemantics EAPredicateNormalization
 EAPredicateCut EAPredicateBoundedDeltaSyntax EAPredicateBoundedDeltaSemantics
 EAModelCompleteness EADoubleCutDownward.
From Pi1Reflection Require StandardPart.
From Pi1Reification Require Cuts.
From Pi1Limits Require RankPadding RankIteration.
Unset Implicit Arguments.

Definition sentence k bad := epb_delta_negative 1 (RankPadding.padded k bad).

Section Denial.
Context (classic:h_classical) (k:nat) (bad:formula)
 (bd:delta0b TEA bad=true) (sc:scoped 1 bad=true).

Lemma accepted : pi1_pred_sentenceb (sentence k bad)=true.
Proof.
 destruct(RankPadding.syntax k bad bd sc) as [h s].
 apply epb_delta_negative_guard;[exact (proj2(proj1(delta0b_correct TEA _) h))|exact s].
Qed.

Lemma language : formula_wf TPred(sentence k bad)=true /\ closed(sentence k bad)=true.
Proof.
 pose proof accepted as ok. unfold pi1_pred_sentenceb in ok.
 repeat rewrite andb_true_iff in ok;tauto.
Qed.

Theorem ordinary : Provable TEA (Iff (StandardPart.flat(sentence k bad)) (All(Not bad))).
Proof.
 destruct language as [wf cls]. destruct (RankPadding.syntax k bad bd sc) as [wp sp].
 apply (@ea_model_semantic_completeness classic).
 - destruct(proj1(delta0b_correct TEA _) bd) as [wb _].
   unfold Iff,And;cbn [formula_wf];rewrite (StandardPart.language _ wf),wb;reflexivity.
 - unfold closed,Iff,And;cbn [scoped];rewrite (StandardPart.scope 0 _ cls),sc;reflexivity.
 - intros M hm rho. pose (A:=er_model_algebra M hm).
   apply (proj2(er_iff_denote M classic _ _ _)).
   change (er_formula_denote M rho (StandardPart.flat(sentence k bad)) <->
      forall p,~er_formula_denote M (er_extend M p rho) bad).
   rewrite (StandardPart.model M A _ wf rho).
   unfold sentence;rewrite (epb_delta_negative_denote M classic hm 1 _ rho wp sp).
   change ((forall y,~er_formula_denote M (er_extend M y rho)(RankPadding.padded k bad)) <->
      forall p,~er_formula_denote M (er_extend M p rho) bad).
   split.
   + intros none p yes. destruct(RankPadding.total M hm k p) as (a & j & n & y & graph).
     apply(none y),(proj2(RankPadding.decode M classic hm k bad y rho)).
     exists p,a,j,n;auto.
   + intros none y yes. destruct(proj1(RankPadding.decode M classic hm k bad y rho) yes)
       as (p & a & j & n & _ & counter). exact(none p counter).
Qed.

Lemma guarded_by two (reject:forall M,er_model M -> forall y rho,
 eas_domain M (Cuts.domain two)y -> ~er_formula_denote M (er_extend M y rho)(RankPadding.padded k bad)):
 Provable TEA (Cuts.on_cut two (sentence k bad)).
Proof.
 destruct language as [wf cls]. destruct(RankPadding.syntax k bad bd sc) as [wp sp].
 assert (ds:scoped 1(Cuts.domain two)=true) by (destruct two;reflexivity).
 replace (Cuts.on_cut two (sentence k bad)) with
   (translate(ea_arithmetic_interpretation(Cuts.domain two))(sentence k bad)) by (destruct two;reflexivity).
 apply (@ea_model_semantic_completeness classic).
 - apply ea_arithmetic_translate_language;[destruct two;reflexivity|exact wf].
 - apply translate_closed;[now apply ea_arithmetic_interpretation_scoped|exact cls].
 - intros M hm rho. pose(A:=er_model_algebra M hm).
   apply(proj2(eas_interpretation_denote M A _ _ ds wf rho)).
   set(D:=eas_domain M (Cuts.domain two)).
   assert(down:epn_initial_segment M D).
   { destruct two;[apply (ecd_initial_segment M classic hm)|].
     intros x y leq hy;exact(eas_superexp_downward M classic hm x y hy leq). }
   change (forall y,D y -> forall cap,D cap -> ~sum_rel_denote M D
     (er_extend M cap (er_extend M y rho))(epb_delta_matrix 1 (RankPadding.padded k bad) S 0)).
   intros y inside cap paid witness.
   assert (seen:er_formula_denote M (er_extend M y rho)(RankPadding.padded k bad)).
   { apply (epb_delta_existential_cut_sound M classic hm D 1 _ _ down wp sp).
     - intros [|i] fit;[exact inside|lia].
     - apply (proj2(epn_ex_denote M classic D (er_extend M y rho) _)).
       exists cap;auto. }
   exact (reject M hm y rho inside seen).
Qed.

Variable check:formula.
Hypothesis checked:delta0b TEA check=true.
Hypothesis initial:forall M, er_model M -> forall rho p,
 er_formula_denote M (er_extend M p rho) bad ->
 exists r,er_order M r p /\ RankIteration.row M check rho r p.
Hypothesis step:forall M, er_model M -> forall rho, RankIteration.one_rank M check rho k.
Hypothesis cut_free:forall M, er_model M -> forall rho z q, er_zero M z ->
 ~RankIteration.row M check rho z q.

Theorem guarded two : Provable TEA (Cuts.on_cut two (sentence k bad)).
Proof.
   apply guarded_by;intros M hm y rho inside seen.
   destruct(er_zero_total M (er_model_algebra M hm)) as [z hz].
   destruct(RankPadding.from_cut M classic hm k check bad checked two y rho inside seen
      (initial M hm rho)(step M hm rho) z hz) as (n & top & q & half & tower & fit & last).
   exact (cut_free M hm rho z q hz last).
Qed.

Theorem removal_implies
 (remove: pi1_pred_sentenceb(sentence k bad)=true ->
  Provable TEA(ea_superexp_translation(sentence k bad)) ->
  Provable TEA(ea_double_superexp_translation(sentence k bad)) ->
  Provable TEA(StandardPart.flat(sentence k bad))) :
 Provable TEA (All(Not bad)).
Proof.
 pose proof(remove accepted (guarded false) (guarded true)) as plain.
 pose proof ordinary as equiv.
 apply (@ea_model_semantic_completeness classic).
 - cbn [formula_wf];exact(proj1(proj1(delta0b_correct TEA _) bd)).
 - exact sc.
 - intros M hm rho;apply (proj1(proj1(er_iff_denote M classic _ _ _)
       (er_provable_sound M classic hm _ equiv rho))).
   exact(er_provable_sound M classic hm _ plain rho).
Qed.
End Denial.

Print Assumptions accepted.
Print Assumptions ordinary.
Print Assumptions guarded.
Print Assumptions removal_implies.
