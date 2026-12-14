(** Bound the untagged certificate consumed by inspect and compare using only
    the written fields of the equality premise. *)
From PTSrk Require Import -(notations) Syntax.
From ManuscriptSourceDecoration Require Import SourceCut SourceEquations Coherence.
From ManuscriptElaborationCost Require Import Weight Operations TaggedPrice ComparisonPrice.

Fixpoint original_fields {n G s t T} (e:@E.equal n G s t T) := match e with
| E.equal_reflexive _ t _ _ => raw t
| E.equal_symmetric _ _ _ _ d | E.equal_conversion _ _ _ _ _ _ d _ => original_fields d
| E.equal_beta _ _ _ t u _ _ _ _ _ _ => raw t+raw u
| E.equal_product _ _ A' B _ _ _ l r => raw A'+raw B+original_fields l+original_fields r
| E.equal_application _ _ _ _ f' u _ l r => raw f'+raw u+original_fields l+original_fields r
| E.equal_lambda _ _ _ _ _ _ _ _ _ d _ => original_fields d
| E.equal_transitive _ _ _ _ _ l r => original_fields l+original_fields r end.

Ltac source_equation :=
 cbn [original_equation E.equal_rect];
 repeat match goal with |- context C [E.equal_rect _ _ _ _ _ _ _ _ _ ?n ?G ?s ?t ?T ?e] =>
   let g:=context C[original_equation n G s t T e] in change g end.
Ltac max_ceiling k a b :=
 pose proof (ceiling_mono k _ _ (Nat.le_max_l a b));
 pose proof (ceiling_mono k _ _ (Nat.le_max_r a b));
 pose proof (ceiling_pos k (Nat.max a b)).
Theorem original_price n G s t T (e:@E.equal n G s t T) : forall k,original_fields e<=k ->
 cost (original_equation _ _ _ _ _ e)<=ceiling k (height e).
Proof.
 induction e;intros k K;cbn [original_fields height] in *;source_equation;
 try (specialize (IHe k ltac:(lia)));try (specialize (IHe1 k ltac:(lia)));
 try (specialize (IHe2 k ltac:(lia))).
 - measure. unfold ceiling,raw in *;cbn [Nat.pow];lia.
 - measure. rewrite ceiling_step;pose proof (ceiling_pos k (height e));nia.
 - measure. max_ceiling k (height e1) (height e2);rewrite ceiling_step;nia.
 - measure. unfold raw,dummy,ceiling in *;cbn [term Nat.pow];lia.
 - eapply Nat.le_trans;[apply pi_price|]. unfold raw in K.
   max_ceiling k (height e1) (height e2). rewrite ceiling_step. fold (@erase) (@untagged);nia.
 - measure. pose proof (count_cost _ _ _ (original_equation _ _ _ _ _ e2)).
   unfold dummy;cbn [term];rewrite ceiling_step;nia.
 - measure. pose proof (count_cost _ _ _ (original_equation _ _ _ _ _ e1));
   pose proof (count_cost _ _ _ (original_equation _ _ _ _ _ e2)).
   max_ceiling k (height e1) (height e2). unfold raw in K.
   rewrite ceiling_step;fold (@erase) (@untagged);nia.
 - rewrite ceiling_step;nia.
Qed.
Print Assumptions original_price.

Definition input_budget := @account (fun n G s t T (e:@E.equal n G s t T) =>
 ceiling (original_fields e) (height e)).
Arguments input_budget {n G s T} p.

Lemma supply_budget n G s T (p:@E.typ n G s T) : supply p<=input_budget p.
Proof.
 unfold supply,input_budget;induction p;cbn [account];try lia.
 pose proof (original_price _ _ _ _ _ e _ (Nat.le_refl _));lia.
Qed.

Theorem input_compare_bits n G s T (p:@E.typ n G s T) D U (q:E.typ D s U) C k :
 input_budget p<=k -> input_budget q<=k -> aligned_at C k ->
 let z:=envelope k (compare_height p) in
 bits (fst (compare _ _ _ _ p _ _ q C))<=1+96*(n+2*z+1)*z.
Proof.
 intros P Q M;apply compare_bits;[exact (Nat.le_trans _ _ _ (supply_budget _ _ _ _ p) P)|
 exact (Nat.le_trans _ _ _ (supply_budget _ _ _ _ q) Q)|exact M].
Qed.
Print Assumptions input_compare_bits.
