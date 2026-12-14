(** A closed predicate-language instance of the ranked stamp.  The three
    universal registers, from outside in, are stamp, proof and evaluation cap. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories Hilbert HSetSemantics RelationalInterpretation
 SuperexponentialCut EAInterpretation EARelationalSemantics EARelationalModelLaws
 SumRelationalSemantics EASumSemantics EACutSumSemantics EAPredicateNormalization
 EAPredicateCut EAPredicateBoundedDeltaSyntax EAPredicateBoundedDeltaSemantics
 EAModelCompleteness EADoubleCutDownward EANativeTowerSemantics ArithmeticGraphs
 TraceFormulas EANativeCodingSyntax EARelationalRecurrences EANativeModelLaws.
From Pi1Reflection Require StandardPart.
From Pi1Reification Require Cuts.
From Pi1Limits Require RankPadding RankIteration RankStamp StampedReduction.
Unset Implicit Arguments.

Definition sentence stride overhead refutes graph :=
 epb_delta_negative 2 (RankStamp.matrix stride overhead refutes graph).

(** Under the bounded rank binder the local environment is [r;p]. *)
Definition exchange i := match i with 0=>1 | 1=>0 | S(S j)=>S(S j) end.
Definition rank_coverage refutes graph :=
 All (Imp refutes (bounded_exists (Var 0) (ren exchange graph))).

Section Denial.
Context (classic:h_classical) (stride overhead:nat) (refutes graph:formula)
 (ref_bd:delta0b TEA refutes=true) (ref_sc:scoped 1 refutes=true)
 (rank_bd:delta0b TEA graph=true) (rank_sc:scoped 2 graph=true).
Let payload:=RankStamp.matrix stride overhead refutes graph.
Let formed:=RankStamp.syntax stride overhead refutes graph ref_bd ref_sc rank_bd rank_sc.

Lemma accepted : pi1_pred_sentenceb (sentence stride overhead refutes graph)=true.
Proof.
 destruct formed as [b sc]. apply epb_delta_negative_guard;
 [exact(proj2(proj1(delta0b_correct TEA _) b))|exact sc].
Qed.

Lemma language : formula_wf TPred(sentence stride overhead refutes graph)=true /\
 closed(sentence stride overhead refutes graph)=true.
Proof. pose proof accepted as ok. unfold pi1_pred_sentenceb in ok.
 repeat rewrite andb_true_iff in ok;tauto. Qed.

Theorem cap_read M (hm:er_model M) rho p y cap :
 let tau:=er_extend M p (er_extend M y rho) in
 sum_rel_denote M (fun _=>True) (er_extend M cap tau) (epb_delta_matrix 2 payload S 0) <->
 er_term_denote M tau (epb_delta_bound 2 payload) cap /\
 er_formula_denote M (er_extend M p rho) refutes /\
 exists r n, er_order M r p /\ RankIteration.row M graph rho r p /\
   RankStamp.figures M stride overhead p r n y.
Proof.
 intros tau;destruct formed as [bd sc].
 rewrite(epb_delta_matrix_denote M classic hm 2 payload S 0 (er_extend M cap tau) bd sc).
 apply and_iff_compat_l. exact (RankStamp.decode M classic hm stride overhead refutes graph rho p y).
Qed.

Definition rank_available := forall M, er_model M -> forall rho p,
 er_formula_denote M (er_extend M p rho) refutes ->
 exists r, er_order M r p /\ RankIteration.row M graph rho r p.

Lemma coverage_read M (hm:er_model M) rho :
 er_formula_denote M rho (rank_coverage refutes graph) <->
 forall p, er_formula_denote M (er_extend M p rho) refutes ->
 exists r, er_order M r p /\ RankIteration.row M graph rho r p.
Proof.
 pose(A:=er_model_algebra M hm).
 assert (read:forall p, er_formula_denote M (er_extend M p rho)
      (bounded_exists (Var 0) (ren exchange graph)) <->
      exists r, er_order M r p /\ RankIteration.row M graph rho r p).
 { intro p;set(tau:=er_extend M p rho).
   rewrite(enc_bounded_exists_denote M classic A tau (Var 0) _ p (er_var_eval M A tau 0)).
   assert (swap:forall r, er_formula_denote M (er_extend M r tau)(ren exchange graph) <->
           RankIteration.row M graph rho r p).
   { intro r;rewrite(er_formula_denote_ren M A);apply er_formula_valuation_proper;[exact A|].
     intros [|[|i]];apply er_eq_refl,A. }
   split; intros [r [small seen]];exists r;split;[exact small|apply(proj1(swap r)),seen|
       exact small|apply(proj2(swap r)),seen]. }
 split;intros all p bad;[apply(proj1(read p))|apply(proj2(read p))];exact(all p bad).
Qed.

Lemma coverage (proof:Provable TEA(rank_coverage refutes graph)):rank_available.
Proof.
 intros M hm rho. apply(proj1(coverage_read M hm rho)).
 exact(er_provable_sound M classic hm _ proof rho).
Qed.

Theorem ordinary (ranks:rank_available) :
 Provable TEA (Iff (StandardPart.flat(sentence stride overhead refutes graph)) (All(Not refutes))).
Proof.
 destruct language as [wf cls]. destruct formed as [bd sc].
 apply (@ea_model_semantic_completeness classic).
 - destruct(proj1(delta0b_correct TEA _) ref_bd) as [wb _].
   unfold Iff,And;cbn [formula_wf];rewrite (StandardPart.language _ wf),wb;reflexivity.
 - unfold closed,Iff,And;cbn [scoped];rewrite (StandardPart.scope 0 _ cls),ref_sc;reflexivity.
 - intros M hm rho. pose (A:=er_model_algebra M hm).
   apply (proj2(er_iff_denote M classic _ _ _)).
   change (er_formula_denote M rho (StandardPart.flat(sentence stride overhead refutes graph)) <->
      forall p,~er_formula_denote M (er_extend M p rho) refutes).
   rewrite (StandardPart.model M A _ wf rho).
   unfold sentence;rewrite (epb_delta_negative_denote M classic hm 2 _ rho bd sc).
   change ((forall y p,~er_formula_denote M (er_extend M p (er_extend M y rho)) payload) <->
      forall p,~er_formula_denote M (er_extend M p rho) refutes).
   split.
   + intros none p bad. destruct(ranks M hm rho p bad) as [r [small read]].
     destruct(RankStamp.total M hm stride overhead p r) as (n & y & fig).
     apply(none y p),(proj2(RankStamp.decode M classic hm stride overhead refutes graph rho p y)).
     split;[exact bad|exists r,n;auto].
   + intros none y p seen. apply(none p).
     exact(proj1(proj1(RankStamp.decode M classic hm stride overhead refutes graph rho p y) seen)).
Qed.

(** Local normalization can be supplied directly, or assembled one rank
    at a time by StampedReduction.on_tower. All quantities are internal
    elements even in a nonstandard model. *)
Definition local_normalization check := forall M, er_model M -> forall rho p r n y z top,
 er_formula_denote M (er_extend M p rho) refutes ->
 er_order M r p -> RankIteration.row M graph rho r p ->
 RankStamp.figures M stride overhead p r n y ->
 ent_bounded_tower M n top -> er_zero M z ->
 exists out, er_order M out top /\ RankIteration.row M check rho z out.

Theorem guarded_by check (normal:local_normalization check)
 (cut_free:forall M, er_model M -> forall rho z q, er_zero M z -> ~RankIteration.row M check rho z q)
 two : Provable TEA (Cuts.on_cut two (sentence stride overhead refutes graph)).
Proof.
 destruct language as [wf cls]. destruct formed as [bd sc].
 assert (ds:scoped 1(Cuts.domain two)=true) by (destruct two;reflexivity).
 replace (Cuts.on_cut two (sentence stride overhead refutes graph)) with
   (translate(ea_arithmetic_interpretation(Cuts.domain two))(sentence stride overhead refutes graph))
   by (destruct two;reflexivity).
 apply (@ea_model_semantic_completeness classic).
 - apply ea_arithmetic_translate_language;[destruct two;reflexivity|exact wf].
 - apply translate_closed;[now apply ea_arithmetic_interpretation_scoped|exact cls].
 - intros M hm rho. pose(A:=er_model_algebra M hm).
   apply(proj2(eas_interpretation_denote M A _ _ ds wf rho)).
   set(D:=eas_domain M (Cuts.domain two)).
   assert(down:epn_initial_segment M D).
   { destruct two;[apply (ecd_initial_segment M classic hm)|].
     intros x y leq hy;exact(eas_superexp_downward M classic hm x y hy leq). }
   change (forall y,D y -> forall p,D p -> forall cap,D cap -> ~sum_rel_denote M D
     (er_extend M cap (er_extend M p (er_extend M y rho))) (epb_delta_matrix 2 payload S 0)).
   intros y inside p pfit cap cfit witness.
   assert (seen:er_formula_denote M (er_extend M p (er_extend M y rho)) payload).
   { apply (epb_delta_existential_cut_sound M classic hm D 2 _ _ down bd sc).
     - intros [|[|i]] fit;[exact pfit|exact inside|lia].
     - apply (proj2(epn_ex_denote M classic D _ _));exists cap;auto. }
   destruct(proj1(RankStamp.decode M classic hm stride overhead refutes graph rho p y) seen)
     as [bad (r & n & small & read & fig)].
   assert (half:er_addition M n n y) by (destruct fig as (? & ? & ? & ? & _ & _ & _ & _ & _ & h);exact h).
   destruct(RankPadding.tower_on_half M classic hm two n y half inside) as [top tower].
   destruct(er_zero_total M A) as [z zero].
   destruct(normal M hm rho p r n y z top bad small read fig tower zero) as [q [_ qr]].
   exact(cut_free M hm rho z q zero qr).
Qed.

Theorem guarded check (small:delta0b TEA check=true)
 (open_code:forall M, er_model M -> forall rho p r, er_formula_denote M (er_extend M p rho) refutes ->
   er_order M r p -> RankIteration.row M graph rho r p -> StampedReduction.entry M check rho overhead p r)
 (step:forall M, er_model M -> forall rho,RankIteration.one_rank M check rho stride)
 (cut_free:forall M, er_model M -> forall rho z q, er_zero M z -> ~RankIteration.row M check rho z q)
 two : Provable TEA (Cuts.on_cut two (sentence stride overhead refutes graph)).
Proof.
 refine(guarded_by check _ cut_free two).
 intros M hm rho p r n y z top bad fit read fig tower zero.
 exact(StampedReduction.on_tower M classic hm stride overhead check rho p r n y z top small
   fig tower (open_code M hm rho p r bad fit read) (step M hm rho) zero).
Qed.

Theorem removal_implies (ranks:rank_available)
 (s:Provable TEA(Cuts.on_cut false(sentence stride overhead refutes graph)))
 (ss:Provable TEA(Cuts.on_cut true(sentence stride overhead refutes graph)))
 (remove:pi1_pred_sentenceb(sentence stride overhead refutes graph)=true ->
  Provable TEA(ea_superexp_translation(sentence stride overhead refutes graph)) ->
  Provable TEA(ea_double_superexp_translation(sentence stride overhead refutes graph)) ->
  Provable TEA(StandardPart.flat(sentence stride overhead refutes graph))) :
 Provable TEA (All(Not refutes)).
Proof.
 pose proof(remove accepted s ss) as plain.
 apply (@ea_model_semantic_completeness classic).
 - cbn [formula_wf];exact(proj1(proj1(delta0b_correct TEA _) ref_bd)).
 - exact ref_sc.
 - intros M hm rho;apply (proj1(proj1(er_iff_denote M classic _ _ _)
       (er_provable_sound M classic hm _ (ordinary ranks) rho))).
   exact(er_provable_sound M classic hm _ plain rho).
Qed.
End Denial.

Print Assumptions accepted.
Print Assumptions cap_read.
Print Assumptions coverage.
Print Assumptions ordinary.
Print Assumptions guarded_by.
Print Assumptions guarded.
Print Assumptions removal_implies.
