(** Any bounded matrix in the published graph language can be used, with
    any number of variables. Standard bounds are expressed inside the source
    sentence, so the input remains a single arbitrary canonical inhabitant. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax Hilbert HSetSemantics FullNATInterpretation
 EAInterpretation HFiniteMarginSemantics SuperexponentialCut EARelationalSemantics
 EARelationalModelLaws EASumSemantics EACutSumSemantics EAPredicateCut
 EAPredicateFinitePrefix EAAckermannNumerals EAAckermannCutModels
 SumRelationalSemantics EAModelCompleteness.
From CutTransfer Require Ground Transfer.
From Pi1Reflection Require Ordinary StandardPart Obstruction.
From Pi1Stages Require Intervals.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Fixpoint restrict n k q := match n with
 | 0=>q | S j=>Imp(Intervals.interval k j)(restrict j k q)
 end.
Definition sentence n k q:=hfm_prefix n(restrict n k q).

Lemma matrix n k q (bounds:bounded q)(wf:formula_wf TPred q=true):
 bounded(restrict n k q) /\ formula_wf TPred(restrict n k q)=true.
Proof.
 induction n as [|n [b w]];[auto|]. split;[constructor;auto using Intervals.bounded_interval|].
 cbn [restrict formula_wf];rewrite Intervals.language,w;reflexivity.
Qed.
Lemma scope n k q a (fit:n<=a)(sc:scoped a q=true):scoped a(restrict n k q)=true.
Proof.
 induction n;[exact sc|]. cbn [restrict scoped];apply andb_true_iff;split;
 [apply Intervals.scope;lia|apply IHn;lia].
Qed.
Lemma accepted n k q (bounds:bounded q)(wf:formula_wf TPred q=true)(sc:scoped n q=true):
 pi1_pred_sentenceb(sentence n k q)=true.
Proof.
 destruct(matrix n k q bounds wf)as [b w].
 unfold sentence,pi1_pred_sentenceb,closed;destruct(hfm_prefix_shape n(restrict n k q))as [lang s].
 rewrite lang,s,Nat.add_0_r,w,scope by auto;cbn [andb].
 generalize(restrict n k q)b;intros p bp. clear -bp. induction n;[destruct p;cbn [hfm_prefix pi1_matrixb];apply orb_true_iff;left;now apply boundedb_complete|].
 cbn [hfm_prefix pi1_matrixb];apply orb_true_iff;now right.
Qed.

Lemma restrictions M (classic:h_classical)(HM:er_model M) rho n k q:
 sum_rel_denote M(fun _=>True)rho(restrict n k q) <->
 ((forall i,i<n->exists j,j<=k /\ eaa_index_value M j(rho i))->sum_rel_denote M(fun _=>True)rho q).
Proof.
 induction n as [|n ih].
 - cbn;split;auto;intro use;apply use;intros;lia.
 - cbn [restrict sum_rel_denote];rewrite ih,Intervals.meaning by assumption.
   split;[intros all small;apply all;[apply small;lia|intros;apply small;lia]|].
   intros use last previous;apply use;intros i fit;destruct(Nat.eq_dec i n)as [->|ne];[exact last|apply previous;lia].
Qed.

Lemma named_on_cut M (classic:h_classical)(HM:er_model M) j : forall x,
 eaa_index_value M j x -> eas_domain M superexp_cut_template x.
Proof.
 induction j;intros x h;[exact(eacm_cut_zero M classic HM x h)|].
 destruct h as [u [i s]];exact(eacm_cut_successor M classic HM u x s (IHj u i)).
Qed.

Theorem ordinary (classic:h_classical) n k q m b (bounds:bounded q)
 (wf:formula_wf TPred q=true)(sc:scoped n q=true)
 (term:Transfer.closed_at(Transfer.classifier(sentence n k q)m b)):
 Provable TEA(StandardPart.flat(sentence n k q)).
Proof.
 pose proof (accepted n k q bounds wf sc)as ok.
 unfold pi1_pred_sentenceb in ok;repeat rewrite andb_true_iff in ok;destruct ok as [[lang closed'] _].
 apply(@ea_model_semantic_completeness classic);[now apply StandardPart.language|now apply StandardPart.scope|].
 intros M HM rho. apply (proj2(StandardPart.model M (er_model_algebra M HM) _ lang rho)).
 apply(proj2(eapf_prefix_denote M(fun _=>True)n _ rho));intros tau _ _.
 apply(proj2(restrictions M classic HM tau n k q));intro small.
 assert(each:forall i,i<n->exists j,eaa_index_value M j(tau i)).
 { intros i hi;destruct(small i hi)as [j [_ value]];now exists j. }
 destruct(Obstruction.list_of_names M n tau each)as [xs [len names]].
 pose(p:=restrict n k q). destruct(matrix n k q bounds wf)as [bounded_p legal].
 assert(typed:Transfer.closed_at(Transfer.classifier(Ground.sentence xs p)m b)).
 { unfold Ground.sentence;now rewrite len. }
 assert(in_cut:epn_values_in M(eas_domain M superexp_cut_template)(length xs)tau).
 { intros i hi;eapply named_on_cut;[exact classic|exact HM|apply names;exact hi]. }
 pose proof(StandardPart.no_standard_failure M classic HM tau xs p m b bounded_p legal
    ltac:(rewrite len;apply scope;auto) names in_cut typed)as on_cut.
 apply(proj1(epn_bounded_absolute M _ p
    ltac:(intros x y h xy;exact(eas_superexp_downward M classic HM x y xy h))
    bounded_p legal (length xs) tau ltac:(rewrite len;apply scope;auto) in_cut))in on_cut.
 exact(proj1(restrictions M classic HM tau n k q) on_cut small).
Qed.

Theorem both_cuts (classic:h_classical) n k q m b (bounds:bounded q)
 (wf:formula_wf TPred q=true)(sc:scoped n q=true)
 (term:Transfer.closed_at(Transfer.classifier(sentence n k q)m b)):
 Provable TEA(ea_superexp_translation(sentence n k q)) /\
 Provable TEA(ea_double_superexp_translation(sentence n k q)).
Proof.
 exact(Ordinary.both_cuts classic _ (accepted n k q bounds wf sc)
    (ordinary classic n k q m b bounds wf sc term)).
Qed.
Print Assumptions ordinary.
Print Assumptions both_cuts.
