(** Any smaller arithmetic domain obtained by increasing the required rank
    margin is an initial segment, provably in H. This comparison retains
    bounded quantifiers and all three literal operation graphs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import FullNATInterpretation RelationalInterpretation HFiniteMarginSemantics.
From Pi1Limits Require Import ForwardDeduction ForwardOrdinals ForwardLocal.
Import ListNotations.
Unset Implicit Arguments.

Definition rank m i := h_instance (h_rank_margin_template m) [Var i].
Lemma successor_rank m i :
 rank (S m) i = Ex (And (mem (Var (S i))(Var 0)) (rank m 0)).
Proof.
 assert (same:subst (up_subst (h_slots [Var i])) (h_rank_margin_template m)
              = rank m 0).
 { unfold rank,h_instance. eapply subst_ext_scoped with (n:=1);
   [intros [|j] hi;[reflexivity|lia]|apply h_rank_margin_template_scoped]. }
 change (Ex (And (mem (Var (S i))(Var 0))
                (subst (up_subst (h_slots [Var i])) (h_rank_margin_template m))) = Ex (And (mem (Var (S i))(Var 0)) (rank m 0))).
 now rewrite same.
Qed.
Lemma rank_wf m i : formula_wf TH (rank m i)=true.
Proof. unfold rank;apply h_instance_language;[apply h_rank_margin_template_language|repeat constructor]. Qed.
Lemma rank_ren m i rho : ren rho (rank m i)=rank m (rho i).
Proof. unfold rank;rewrite h_instance_ren by apply h_rank_margin_template_scoped;reflexivity. Qed.

Lemma extend G m i j (edge:h_context_derives G (mem (Var i)(Var j)))
 (r:h_context_derives G (rank m j)) : h_context_derives G (rank (S m) i).
Proof.
 rewrite successor_rank. apply witness with (t:=Var j);[reflexivity| |].
 - change (true && formula_wf TH (rank m 0)=true);now rewrite rank_wf.
 - unfold subst0,rank. cbn [subst And mem subst_term single].
   rewrite h_instance_subst by apply h_rank_margin_template_scoped. exact (pair edge r).
Qed.
Lemma lower m : forall G i,h_context_derives G (rank (S m) i) -> h_context_derives G (rank m i).
Proof.
 induction m as [|m ih];intros G i old;[apply mmc_eq_refl;reflexivity|].
 rewrite successor_rank in old.
 eapply open_witness;[exact old| |apply rank_wf].
 rewrite rank_ren. apply (@extend _ m (S i) 0).
 - apply (mmc_and_left (q:=rank (S m) 0)),HC_assumption;[now left|].
   change (true && formula_wf TH (rank (S m) 0)=true);now rewrite rank_wf.
 - apply ih. apply (mmc_and_right (p:=mem (Var (S i))(Var 0))),HC_assumption;[now left|].
   change (true && formula_wf TH (rank (S m) 0)=true);now rewrite rank_wf.
Qed.
Lemma weaken G m n i (mn:m<=n) (r:h_context_derives G (rank n i)) : h_context_derives G (rank m i).
Proof. induction mn;[exact r|apply IHmn;now apply lower]. Qed.

Lemma segment m n (mn:m<=n) : initial (full_nat_interpretation n)(full_nat_interpretation m).
Proof.
 split.
 - intros G i src. apply pair;[exact (mmc_and_left src)|].
   exact (weaken G m n i mn (mmc_and_right src)).
 - intros G i j y x order. apply pair;[exact (mmc_and_left x)|].
   change (h_context_derives G (rank n i)).
   change (h_context_derives G (Or (mem (Var i)(Var j))(Eq (Var i)(Var j)))) in order.
   pose proof (mmc_and_right y) as ranges. change (h_context_derives G (rank n j)) in ranges.
   case_h order cmp.
   + destruct n as [|n];[apply mmc_eq_refl;reflexivity|].
     eapply extend;[exact cmp|apply lower,ranges].
   + eapply (@transport _ (h_rank_margin_template n) [j] [i]);[apply h_rank_margin_template_language| |exact ranges].
     intros [|k];cbn [name nth];[apply mmc_eq_sym,cmp|destruct k;apply mmc_eq_refl;reflexivity].
Qed.
Lemma same_rows n m : rows (full_nat_interpretation n)(full_nat_interpretation m).
Proof.
 intros p atomic k G wp sp names.
 assert (same:translate (full_nat_interpretation n) p=translate (full_nat_interpretation m) p)
 by (destruct p;try contradiction;reflexivity).
 rewrite same. split;apply h_context_identity,translate_language;[apply full_nat_interpretation_language|exact wp|apply full_nat_interpretation_language|exact wp].
Qed.
Theorem monotone m n (mn:m<=n) phi (ok:pi1_pred_sentenceb phi=true) :
 Provable TH (Imp (full_nat_translation m phi)(full_nat_translation n phi)).
Proof.
 apply restrict;try apply full_nat_interpretation_scoped;try apply full_nat_interpretation_language;
 [apply segment,mn|apply same_rows|exact ok].
Qed.
Print Assumptions segment.
Print Assumptions monotone.
