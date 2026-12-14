(** Extensional specification of the bound-dependent index at all suffixes.
    It quantifies over arbitrary PTS index terms, including those
    constructed by the recursive transition. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context AbstractRewriting DefEq.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From DirectWitness Require Import Run Machine.
From DirectBinder Require Import Shape.
From DirectBinary Require Import Dictionary Parse.
From DirectSymbolic Require Import Window Compare Laws.
Import Core CommonCodes Structural FiniteTables ListNotations.
Infix "∙" := app (at level 29, left associativity).
Definition word xs := Run.quote(Parse.bits xs).
Definition generated xs := Shape.provide(Parse.bits xs).
Definition rho (xs:list closed_term)(i:Fin 12) := nth(Run.number i)xs Run.empty.
Ltac use_law L xs := let H:=fresh in pose proof(L 0 (rho xs)) as H;
 cbn [interpret rho Run.number nth] in H;repeat rewrite lift_closed_zero in H;exact H.
Definition constant xs := repeats ∙ word xs ∙ generated xs.
Definition uniform (c:closed_term) (n:nat) := forall v xs,length xs=n ->
 table_apply (c ∙ v) xs =ᵝ v.
Lemma repeat_correct xs : uniform(constant xs)(S(length xs)).
Proof.
 induction xs as [|b xs IH];intros a args len;destruct args as [|d args];try discriminate.
 - destruct args;[use_law rep0 [a;d]|discriminate].
 - change(table_apply (constant(b::xs) ∙ a ∙ d) args =ᵝ a).
   etransitivity;[apply table_apply_congruent;use_law repS [bit b;word xs;Shape.provide(Parse.bitcell b);generated xs;a;d]|].
   apply IH;injection len;auto.
Qed.
Definition stores (vec:closed_term) (entries:list closed_term) := forall i:closed_term,
 vec ∙ i =ᵝ table_apply i entries.
Lemma smaller c xs : uniform c (S(S(length xs))) ->
 uniform(narrow_op ∙ word xs ∙ c)(S(length xs)).
Proof.
 intros U v args len. etransitivity.
 - apply table_apply_congruent;use_law cut_index [word xs;c;v].
 - apply (U v (point 4 0::args));cbn;congruence.
Qed.
Lemma project_tail v xs h vs : stores v(h::vs) -> stores(tail_op ∙ word xs ∙ v)vs.
Proof.
 intros H i. etransitivity;[use_law cut_vector [word xs;v;i]|].
 etransitivity;[apply H|]. change (table_apply (skip_op ∙ word xs ∙ i ∙ h) vs =ᵝ table_apply i vs). apply table_apply_congruent;use_law skip_index [word xs;i;h].
Qed.
Lemma project_head c xs h vs v : uniform c(length vs) -> stores v(h::vs) ->
 v ∙ (first_op ∙ word xs ∙ c) =ᵝ h.
Proof.
 intros C V. etransitivity;[apply V|]. change(table_apply (first_op ∙ word xs ∙ c ∙ h) vs =ᵝ h). etransitivity;
 [apply table_apply_congruent;use_law head_index [word xs;c;h]|]. apply C;reflexivity.
Qed.
Fixpoint compare_words (p w:list bool) := match p,w with
 |[],[]=>same_le|[],_::_=>shorter|_::_,[]=>longer
 |a::s,b::t=>advance a b(compare_words s t) end.
Fixpoint values p w := represent(compare_words p w)::
 match w with []=>[represent(compare_words p [])]|_::t=>values p t end.
Lemma size p xs : length(values p xs)=S(S(length xs)).
Proof. induction xs;cbn;congruence. Qed.
Definition rest_values p w := tl(values p w).
Lemma parts p w : values p w=represent(compare_words p w)::rest_values p w.
Proof. destruct w;reflexivity. Qed.
Lemma rest_size p w : length(rest_values p w)=S(length w).
Proof. pose proof(size p w) as H;rewrite (parts p w) in H;cbn in H;lia. Qed.
Definition initial w := empty ∙ word w ∙ generated w.
Lemma initial_correct w : stores(initial w)(values [] w).
Proof.
 induction w as [|b w IH];intro i.
 - use_law init0 [i].
 - etransitivity;[use_law initS [bit b;word w;Shape.provide(Parse.bitcell b);generated w;i]|].
   apply IH.
Qed.
Definition step w c a v := delta ∙ word w ∙ generated w ∙ c ∙ bit a ∙ v.
Lemma step_correct w : forall c a p v,uniform c(S(length w)) ->
 stores v(values p w) -> stores(step w c a v)(values(a::p)w).
Proof.
 induction w as [|b w IH];intros c a p v C V i.
 - use_law next0 [c;bit a;v;i].
 - set (k:=narrow_op ∙ word w ∙ c). set (tail:=tail_op ∙ word w ∙ v).
   assert (K:uniform k(S(length w))) by (apply smaller;exact C).
   assert (T:stores tail(values p w)) by (apply project_tail with (h:=represent(compare_words p(b::w)));exact V).
   assert (read:tail ∙ (first_op ∙ word w ∙ k) =ᵝ represent(compare_words p w)).
   { apply project_head with (vs:=rest_values p w);[rewrite rest_size;exact K|rewrite <-parts;exact T]. }
   etransitivity;[use_law nextS [bit b;word w;Shape.provide(Parse.bitcell b);generated w;c;bit a;v;i]|].
   etransitivity;[apply (IH k a p tail K T)|].
   change (table_apply (i ∙ (update ∙ bit a ∙ bit b ∙ (tail ∙ (first_op ∙ word w ∙ k)))) (values (a::p) w) =ᵝ table_apply (i ∙ represent(advance a b(compare_words p w))) (values (a::p) w)).
   apply table_apply_congruent,beta_app;[reflexivity|].
   exact (beta_trans (beta_app (beta_refl _) read) (updated a b (compare_words p w))).
Qed.
Definition comparison p w := scan ∙ word w ∙ generated w ∙ word p ∙ generated p.
Lemma scanned p w : stores(comparison p w)(values p w).
Proof.
 induction p as [|a p IH];intro i.
 - etransitivity;[eapply beta_app;[use_law scan0 [word w;generated w]|reflexivity]|apply initial_correct].
 - etransitivity;[eapply beta_app;[use_law scanS [word w;generated w;bit a;word p;Shape.provide(Parse.bitcell a);generated p]|reflexivity]|].
   apply (step_correct w (constant w) a p _ (repeat_correct w) IH).
Qed.
Definition answer p w := Compare.term ∙ word w ∙ generated w ∙ word p ∙ generated p.
Definition passes s := match s with shorter|same_le=>true|_=>false end.
Theorem correct p w : answer p w =ᵝ if passes(compare_words p w) then Top else Bottom.
Proof.
 etransitivity;[use_law final [word w;generated w;word p;generated p]|].
 assert (H:comparison p w ∙ (first_op ∙ word w ∙ constant w) =ᵝ represent(compare_words p w)).
 { apply project_head with (vs:=rest_values p w);[rewrite rest_size;apply repeat_correct|rewrite <-parts;apply scanned]. }
 etransitivity;[exact (beta_app (beta_app (beta_app (beta_app H (beta_refl Top)) (beta_refl Bottom)) (beta_refl Top)) (beta_refl Bottom))|].
 destruct(compare_words p w);apply(HeadConversionCheck.compare_sound 128);vm_compute;reflexivity.
Qed.
Print Assumptions correct.
Print Assumptions step_correct.
