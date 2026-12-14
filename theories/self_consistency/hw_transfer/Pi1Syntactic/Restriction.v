(** Syntactic bounded absoluteness and universal restriction. The only
    arithmetical input is the object-theory proof of downward closure. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Hilbert Theories TheoryHilbertContext TheoryPropositionalSeeds
 EAInterpretation RelationalInterpretation HFiniteMarginSemantics.
From Pi1Reflection Require StandardPart.
From EqualityPatterns Require Logic.
Import ListNotations.
Unset Implicit Arguments.

Section Cut.
Variable dom : nat -> formula.
Hypothesis language : forall i, formula_wf TEA (dom i) = true.
Hypothesis shift : forall i, ren S (dom i) = dom (S i).
Hypothesis downward : forall i j, Provable TEA (Imp (dom j) (Imp (le (Var i) (Var j)) (dom i))).
Local Abbreviation cut := (translate (ea_arithmetic_interpretation (dom 0))).
Local Abbreviation D := (theory_context_derives TEA).
Definition live n G := forall i, i<n -> In (dom i) G.
Lemma next n G (bank : live n G) : live (S n) (dom 0 :: map (ren S) G).
Proof.
  intros [|i] hi; [now left|right; rewrite <-shift; apply in_map,bank; lia].
Qed.
Lemma widen n G H (bank : live n G) (inc : incl G H) : live n H.
Proof. intros i hi; apply inc,bank,hi. Qed.

Definition equivalent G a b := D G (Imp a b) /\ D G (Imp b a).
Lemma reflexive G p (ok:formula_wf TEA p=true) : equivalent G p p.
Proof. split; now apply theory_context_identity. Qed.
Lemma contrapositive G p q (pq:D G (Imp p q)) : D G (Imp (Not q) (Not p)).
Proof.
  pose proof (theory_context_language pq) as wf; apply andb_true_iff in wf as [wp wq].
  apply theory_context_deduction; [exact wq|]. apply Logic.deny; [exact wp|].
  apply (Logic.contra TEA _ q).
  - eapply TC_mp; [do 2 apply Logic.push; exact pq|apply Logic.top; exact wp].
  - apply Logic.push, Logic.top; exact wq.
Qed.
Lemma implication G a a' b b' (aa:D G (Imp a' a)) (bb:D G (Imp b b')) :
 D G (Imp (Imp a b) (Imp a' b')).
Proof.
  pose proof (theory_context_language aa) as wa; change (formula_wf TEA a' && formula_wf TEA a = true) in wa; apply andb_true_iff in wa as [wa' wa].
  pose proof (theory_context_language bb) as wb; change (formula_wf TEA b && formula_wf TEA b' = true) in wb; apply andb_true_iff in wb as [wb wb'].
  apply theory_context_deduction; [cbn; now rewrite wa,wb|].
  apply theory_context_deduction; [exact wa'|].
  eapply TC_mp; [do 2 apply Logic.push; exact bb|].
  eapply TC_mp; [apply Logic.push, Logic.top; cbn; now rewrite wa,wb|].
  eapply TC_mp; [do 2 apply Logic.push; exact aa|apply Logic.top; exact wa'].
Qed.

Lemma bounded_matrix p (bp:bounded p) : forall n G, formula_wf TPred p=true ->
  scoped n p=true -> live n G -> equivalent G (StandardPart.flat p) (cut p).
Proof.
  induction bp as [a b|f a|f a b|f a b c|p bp ih|p q bp ip bq iq|t p fresh bp ih];
    intros n G wf sc bank.
  1-4: apply reflexive,ea_arithmetic_translate_language; auto.
  - destruct (ih n G wf sc bank) as [fw bw]; split; now apply contrapositive.
  - apply andb_true_iff in wf as [wl wr]; apply andb_true_iff in sc as [sl sr].
    destruct (ip n G wl sl bank) as [fl bl], (iq n G wr sr bank) as [fr br].
    split; now apply implication.
  - change ((true && term_wf TPred t) && formula_wf TPred p=true) in wf.
    apply andb_true_iff in wf as [wt wp]; cbn in wt.
    destruct t as [j| | | ]; try discriminate.
    destruct j as [|j]; [discriminate|].
    change ((true && (S j <? S n)) && scoped (S n) p = true) in sc.
    apply andb_true_iff in sc as [hj sp]. cbn in hj; apply Nat.ltb_lt in hj.
    set (edge := le (Var 0) (Var (S j))).
    set (A := StandardPart.flat p). set (B := cut p).
    change (equivalent G (All (Imp edge A)) (All (Imp (dom 0) (Imp edge B)))).
    assert (wa : formula_wf TEA A=true) by (apply StandardPart.language,wp).
    assert (wb : formula_wf TEA B=true) by (apply ea_arithmetic_translate_language; auto).
    pose proof (next _ _ bank) as inner.
    split; apply theory_context_all_map.
    + apply theory_context_deduction; [exact wa|]. apply theory_context_deduction; [apply language|].
      apply theory_context_deduction; [reflexivity|].
      assert (env : live (S n) (edge :: dom 0 :: Imp edge A :: map (ren S) G)).
      { eapply widen; [exact inner|]. intros x [<-|member]; simpl; auto. }
      eapply TC_mp; [exact (proj1 (ih _ _ wp sp env))|].
      { eapply TC_mp; [do 2 apply Logic.push; apply Logic.top; exact wa|apply Logic.top; reflexivity]. }
    + apply theory_context_deduction; [cbn; now rewrite language,wb|].
      apply theory_context_deduction; [reflexivity|].
      assert (admit0:D (edge :: Imp (dom 0) (Imp edge B) :: map (ren S) G) (dom 0)).
      { eapply TC_mp; [eapply TC_mp; [apply TC_theorem; exact (downward 0 (S j))|]|apply Logic.top;reflexivity].
        apply TC_assumption; [do 2 right; rewrite <-shift; apply in_map,bank; lia|apply language]. }
      eapply TC_mp; [apply theory_context_deduction; [apply language|]|exact admit0].
      assert (env : live (S n) (dom 0 :: edge :: Imp (dom 0) (Imp edge B) :: map (ren S) G)).
      { eapply widen; [exact inner|]. intros x [<-|member]; simpl; auto. }
      eapply TC_mp; [exact (proj2 (ih _ _ wp sp env))|].
      { eapply TC_mp; [eapply TC_mp; [do 2 apply Logic.push; apply Logic.top; change (formula_wf TEA (dom 0) && (true && formula_wf TEA B) = true); now rewrite language,wb|
             apply Logic.top,language]|apply Logic.push,Logic.top;reflexivity]. }
Qed.

Lemma prefix n p (bounded_p:bounded p) (legal:formula_wf TPred p=true) :
 forall arity G, scoped (n+arity) p=true -> live arity G ->
 D G (Imp (StandardPart.flat (hfm_prefix n p)) (cut (hfm_prefix n p))).
Proof.
 induction n as [|n ih]; intros arity G sc bank.
 - exact (proj1 (bounded_matrix p bounded_p _ _ legal sc bank)).
 - change (D G (Imp (All (StandardPart.flat (hfm_prefix n p))) (All (Imp (dom 0) (cut (hfm_prefix n p)))))).
   apply theory_context_all_map. apply theory_context_deduction.
   + apply StandardPart.language. now rewrite (proj1 (hfm_prefix_shape n p)).
   + apply theory_context_deduction; [apply language|].
     apply TC_mp with (p:=StandardPart.flat (hfm_prefix n p)).
     * apply (ih (S arity)); [replace (n+S arity) with (S n+arity) by lia;exact sc|].
       eapply widen; [exact (next _ _ bank)|]. simpl; intros x [<-|hx];simpl;auto.
     * apply Logic.push,Logic.top,StandardPart.language. now rewrite (proj1 (hfm_prefix_shape n p)).
Qed.

Theorem restrict phi (syntax:pi1_pred_sentenceb phi=true) (ea:Provable TEA (StandardPart.flat phi)) :
 Provable TEA (cut phi).
Proof.
 destruct (hfm_accepted_decompose phi syntax) as (n & p & _ & -> & bp & wp & sp).
 apply theory_context_empty_provable. eapply TC_mp; [apply (prefix n p bp wp 0 []); [now rewrite Nat.add_0_r|intros i hi;lia]|now apply TC_theorem].
Qed.
End Cut.
Print Assumptions bounded_matrix.
Print Assumptions restrict.
