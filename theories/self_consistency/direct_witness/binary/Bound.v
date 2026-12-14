(** Keep the very same witness bound when removing flatten's arithmetic
    temporaries. Every temporary has to fit, even in a product by zero. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermGraphs ArithmeticTraceSyntax ArithmeticTraceDeductions.
From DirectBinary Require Import Language.
Import E ArithmeticTermGraphs.ArithmeticTermGraphs ArithmeticTraceSyntax.ArithmeticTraceSyntax.
Lemma caps t : forall w rho z v, v z<=v w -> holds v (embed (graph w rho t z)) ->
 cap (fun i=>v(rho i)) t<=v w.
Proof.
 induction t; intros w rho z v Z H; pose proof (graph_sound _ _ _ _ _ H) as V;
 cbn [graph embed embed_atom BEx holds term_value shift_term rename_term] in H;
 cbn [term_value] in V; cbn [cap]; try (rewrite V; assumption); try lia.
 - destruct H as [x [X [A B]]]. rewrite V. apply Nat.max_lub; [exact Z|].
   exact (IHt (S w) (fun i=>S(rho i)) 0 (extend x v) X A).
 - destruct H as [x [X [y [Y [A [B C]]]]]]. rewrite V. apply Nat.max_lub; [exact Z|].
   apply Nat.max_lub; [exact (IHt1 (S(S w)) (fun i=>S(S(rho i))) 1 (extend y (extend x v)) X A)
    |exact (IHt2 (S(S w)) (fun i=>S(S(rho i))) 0 (extend y (extend x v)) Y B)].
 - destruct H as [x [X [y [Y [A [B C]]]]]]. rewrite V. apply Nat.max_lub; [exact Z|].
   apply Nat.max_lub; [exact (IHt1 (S(S w)) (fun i=>S(S(rho i))) 1 (extend y (extend x v)) X A)
    |exact (IHt2 (S(S w)) (fun i=>S(S(rho i))) 0 (extend y (extend x v)) Y B)].
 - destruct H as [x [X [A B]]]. rewrite V. apply Nat.max_lub; [exact Z|].
   exact (IHt (S w) (fun i=>S(rho i)) 0 (extend x v) X A).
Qed.
Lemma atoms t u rel w rho v :
 holds v (embed (flatten_atom rel w rho t u)) ->
 cap (fun i=>v(rho i)) t<=v w /\ cap (fun i=>v(rho i)) u<=v w.
Proof.
 intros [x [X [y [Y [A [B C]]]]]]; split;
 [exact (caps t (S(S w)) (fun i=>S(S(rho i))) 1 (extend y (extend x v)) X A)
 |exact (caps u (S(S w)) (fun i=>S(S(rho i))) 0 (extend y (extend x v)) Y B)].
Qed.
Lemma pointwise F : forall w rho e v, (forall i,e(rho i)=v i) ->
 holds e (embed (flatten w rho F)) <-> realized (e w) v F.
Proof.
 induction F; intros w rho e v R; split; try solve [eapply flatten_realized; eauto]; intro H.
 - destruct (atoms _ _ _ _ _ _ H) as [A B].
   apply ArithmeticTraceDeductions.ArithmeticTraceDeductions.flatten_standard_sound in H.
   rewrite (cap_ext t _ v R) in A. rewrite (cap_ext t0 _ v R) in B.
   cbn [functional holds] in H. rewrite (term_ext _ _ _ R),(term_ext t0 _ _ R) in H. exact (conj A (conj B H)).
 - destruct (atoms _ _ _ _ _ _ H) as [A B].
   apply ArithmeticTraceDeductions.ArithmeticTraceDeductions.flatten_standard_sound in H.
   rewrite (cap_ext t _ v R) in A. rewrite (cap_ext t0 _ v R) in B.
   cbn [functional holds] in H. rewrite (term_ext _ _ _ R),(term_ext t0 _ _ R) in H. exact (conj A (conj B H)).
 - exact H.
 - destruct H as [A B]. split; [apply (IHF1 _ _ _ _ R)|apply (IHF2 _ _ _ _ R)]; assumption.
 - destruct H as [A|B]; [left;apply (IHF1 _ _ _ _ R)|right;apply (IHF2 _ _ _ _ R)]; assumption.
 - intros x X. refine (proj1 (IHF (S w) (lift_rename rho) (extend x e) (extend x v) _) _);
   [intros [|j]; cbn; auto|apply H; change (x<=e(rho n)); rewrite R; exact X].
 - destruct H as [x [X H]]. exists x; split; [exact X|].
   refine (proj1 (IHF (S w) (lift_rename rho) (extend x e) (extend x v) _) H).
   intros [|j]; cbn; auto.
Qed.
Print Assumptions pointwise.
