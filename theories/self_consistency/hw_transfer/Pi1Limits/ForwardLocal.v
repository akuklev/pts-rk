(** Syntactic initial-segment comparison in H. The two interpretations can
    use different graphs. Only the six predicate atoms, equality, domain
    inclusion, and the wide order at the boundary have to be compared. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import RelationalInterpretation HFiniteMarginSemantics.
From Pi1Limits Require Import ForwardDeduction.
Import ListNotations.
Unset Implicit Arguments.

Definition point I i := h_instance (interp_domain I) [Var i].
Definition names I n G := forall i, i<n -> h_context_derives G (point I i).
Definition atom p := match p with
 | Eq _ _ | Rel1 _ _ | Rel2 _ _ _ | Rel3 _ _ _ _ => True | _ => False end.

Lemma self p (s:scoped 1 p=true) : h_instance p [Var 0]=p.
Proof.
 unfold h_instance. rewrite <- (subst_id p) at 2.
 eapply subst_ext_scoped with (n:=1);[intros [|i] hi;[reflexivity|lia]|exact s].
Qed.
Lemma facts I (s:interpretation_scopedb I=true) (l:interpretation_languageb I=true) :
 scoped 1 (interp_domain I)=true /\ formula_wf TH (interp_domain I)=true.
Proof.
 unfold interpretation_scopedb in s;unfold interpretation_languageb in l.
 repeat rewrite andb_true_iff in *;tauto.
Qed.
Lemma older I n G i (s:scoped 1 (interp_domain I)=true) (live:names I n G) (hi:i<n) :
 h_context_derives (map (ren S) G) (point I (S i)).
Proof.
 pose proof (mmc_context_renaming (live i hi) S) as h.
 unfold point in *. rewrite h_instance_ren in h by exact s. exact h.
Qed.
Definition initial A B :=
 (forall G i,h_context_derives G (point A i) -> h_context_derives G (point B i)) /\
 (forall G i j,h_context_derives G (point A j) -> h_context_derives G (point B i) ->
   h_context_derives G (translate B (le (Var i)(Var j))) -> h_context_derives G (point A i)).
Definition rows A B := forall p, atom p -> forall n G, formula_wf TPred p=true ->
 scoped n p=true -> names A n G -> mmc_equivalent G (translate A p) (translate B p).

Section Segment.
Context (A B:relational_interpretation)
 (sa:interpretation_scopedb A=true)(sb:interpretation_scopedb B=true)
 (la:interpretation_languageb A=true)(lb:interpretation_languageb B=true)
 (cut:initial A B)(agree:rows A B).
Local Notation D := h_context_derives.

Lemma bound_step p n j G (hj:j<n) (wp:formula_wf TPred p=true) (live:names A n G)
 (child:forall H,names A (S n) H -> mmc_equivalent H (translate A p)(translate B p)) :
 mmc_equivalent G (translate A (All (Imp (le (Var 0)(Var (S j))) p)))
                  (translate B (All (Imp (le (Var 0)(Var (S j))) p))).
Proof.
 pose proof (facts A sa la) as [sA wA]. pose proof (facts B sb lb) as [sB wB].
 set (e:=le (Var 0)(Var (S j))).
 assert (we:formula_wf TPred e=true) by reflexivity.
 assert (se:scoped (S n) e=true) by
   (unfold e,le;cbn [scoped scoped_term];apply andb_true_iff;split;apply Nat.ltb_lt;lia).
 pose proof (translate_language A e la we) as weA. pose proof (translate_language B e lb we) as weB.
 pose proof (translate_language A p la wp) as wpA. pose proof (translate_language B p lb wp) as wpB.
 pose proof (older A n G j sA live hj) as bound_term.
 change (mmc_equivalent G (All (Imp (interp_domain A)(Imp (translate A e)(translate A p))))
                          (All (Imp (interp_domain B)(Imp (translate B e)(translate B p))))).
 split;apply h_context_all_map;intro_h source;intro_h domain;intro_h edge.
 - assert (wide:D _ (point B 0)) by (unfold point;rewrite self by exact sB;exact domain).
   pose proof (proj2 cut _ 0 (S j) bound_term wide edge) as narrow.
   match goal with |- D ?ctx _ => assert (bank:names A (S n) ctx) end.
   { intros [|i] hi;[exact narrow|do 3 apply mmc_context_cons;apply (older A n G i sA live);lia]. }
   pose proof (proj2 (agree e I _ _ we se bank)) as order.
   pose proof (proj1 (child _ bank)) as body.
   unfold point in narrow;rewrite self in narrow by exact sA.
   exact (HC_mp body (HC_mp (HC_mp source narrow) (HC_mp order edge))).
 - assert (narrow:D _ (point A 0)) by (unfold point;rewrite self by exact sA;exact domain).
   pose proof (proj1 cut _ 0 narrow) as wide.
   match goal with |- D ?ctx _ => assert (bank:names A (S n) ctx) end.
   { intros [|i] hi;[exact narrow|do 3 apply mmc_context_cons;apply (older A n G i sA live);lia]. }
   pose proof (proj1 (agree e I _ _ we se bank)) as order.
   pose proof (proj2 (child _ bank)) as body.
   unfold point in wide;rewrite self in wide by exact sB.
   exact (HC_mp body (HC_mp (HC_mp source wide) (HC_mp order edge))).
Qed.

Theorem bounded_rows p (bp:bounded p) : forall n G, formula_wf TPred p=true ->
 scoped n p=true -> names A n G -> mmc_equivalent G (translate A p)(translate B p).
Proof.
 induction bp as [a b|f a|f a b|f a b c|p bp ih|p q bp ip bq iq|t p fresh bp ih];
   intros n G wf sc live.
 1-4: eapply agree;[exact I|exact wf|exact sc|exact live].
 - apply mmc_equivalent_not,(ih n G wf sc live).
 - apply andb_true_iff in wf as [wp wq];apply andb_true_iff in sc as [sp sq].
   apply mmc_equivalent_imp;[apply (ip n G wp sp live)|apply (iq n G wq sq live)].
 - change ((true && term_wf TPred t) && formula_wf TPred p=true) in wf.
   apply andb_true_iff in wf as [wt wp];cbn in wt.
   destruct (predicate_term_is_variable t wt) as [[|j] ->];[discriminate|].
   change ((true && (S j <? S n)) && scoped (S n) p=true) in sc.
   apply andb_true_iff in sc as [hj sp]. cbn in hj;apply Nat.ltb_lt in hj.
   apply (bound_step p n j G hj wp live);intros H bank;apply (ih _ H wp sp bank).
Qed.

Lemma prefix k p (bp:bounded p) (wp:formula_wf TPred p=true) :
 forall n G,scoped (k+n) p=true -> names A n G ->
 D G (Imp (translate B (hfm_prefix k p))(translate A (hfm_prefix k p))).
Proof.
 destruct (facts A sa la) as [sA wA]. destruct (facts B sb lb) as [sB wB].
 induction k as [|k ih];intros n G sc live.
 - exact (proj2 (bounded_rows p bp n G wp sc live)).
 - apply h_context_all_map.
   assert (w:formula_wf TPred (hfm_prefix k p)=true) by (rewrite (proj1 (hfm_prefix_shape k p));exact wp).
   pose proof (translate_language B _ lb w).
   intro_h source. intro_h domain.
   assert (narrow:D _ (point A 0)) by (unfold point;rewrite self by exact sA;exact domain).
   pose proof (proj1 cut _ 0 narrow) as wide. unfold point in wide;rewrite self in wide by exact sB.
   eapply HC_mp;[apply (ih (S n));[replace (k+S n) with (S k+n) by lia;exact sc|]|exact (HC_mp source wide)].
   intros [|i] hi;[exact narrow|do 2 apply mmc_context_cons;apply (older A n G i sA live);lia].
Qed.

Theorem restrict phi (ok:pi1_pred_sentenceb phi=true) :
 Provable TH (Imp (translate B phi) (translate A phi)).
Proof.
 destruct (hfm_accepted_decompose phi ok) as [k [p [_ [-> [bp [wp sc]]]]]].
 apply h_context_empty_provable,(prefix k p bp wp 0 []);[now rewrite Nat.add_0_r|intros i hi;lia].
Qed.
End Segment.
Print Assumptions bounded_rows.
Print Assumptions restrict.
