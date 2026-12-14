(** Execute the uniform detector on actual trees. Saturation is valid
    even in an open context and from an arbitrary initial register. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine.
From DirectBinder Require Import Shape.
From DirectAlgebra Require Import Algebra.
From DirectSymbolic Require Import Laws AddressLaws.
From DirectSubtraction Require Import Threshold Counter.
Import Core CommonCodes Structural FiniteTables ListNotations.
Local Abbreviation v := NVar.
Definition iter := close(nlams(Window.tree_args++[(74,Algebra.C);(75,register(v 0))])
 (napps(v 74)[register(v 0);v 75;nlams[(76,register(v 0));(77,register(v 0))]
 (Threshold.tick(napps(NClosed operation)[v 0;v 1])(v 77))]))eq_refl.
Definition reg := close(NLam 0 Run.C(register(v 0)))eq_refl.
Definition mark := close(NLam 74 Algebra.C(Balance.bit(v 74)))eq_refl.
Local Abbreviation a := (slot 0).
Local Abbreviation g := (slot 1).
Local Abbreviation x := (slot 2).
Local Abbreviation y := (slot 3).
Local Abbreviation z := (slot 4).
Lemma leaf : law(iter · a · g · Algebra.empty · z)z. Proof. calc. Qed.
Lemma node : let last:=iter · a · g · y · z in
 law(iter · a · g · (Algebra.fork_term · x · y) · z)
 (operation · a · g · (point 2 1) · (point 2 1) · last · last).
Proof. calc. Qed.
Lemma mark0 : law(mark · Algebra.empty)Bottom. Proof. calc. Qed.
Lemma markS : law(mark · (Algebra.fork_term · x · y))Top. Proof. calc. Qed.
Section Open.
Context {n:nat}.
Local Notation tm := (Term nat n).
Infix "∙" := app (at level 29, left associativity).
Ltac instance_at L xs := let H:=fresh in pose proof(L n(Counter.rho xs)) as H; exact H.
Definition iterated k t (u:tm) := use iter k ∙ lift_closed(Algebra.quote t) ∙ u.
Lemma tick_congruent k (u v:tm) : u=ᵝ v -> succ k u=ᵝ succ k v.
Proof. intro H;apply beta_app;[apply beta_app;[reflexivity|exact H]|exact H]. Qed.
Lemma iterates k t (u:tm) : iterated k t u =ᵝ ticks k(count t)u.
Proof.
 induction t as [|l IHl r IHr].
 - instance_at leaf [fuel k;gen k;u;u;u].
 - cbn [count ticks]. etransitivity;[instance_at node [fuel k;gen k;lift_closed(Algebra.quote l);lift_closed(Algebra.quote r);u]|].
   apply tick_congruent,IHr.
Qed.
Lemma many k t (u:tm) : k<count t -> use observe k ∙ iterated k t u =ᵝ lift_closed Top.
Proof.
 intro H;etransitivity;[apply readout|]. etransitivity;[apply congruent,iterates|].
 replace k with (length(repeat false k)) at 2 by apply repeat_length.
 apply saturated. unfold blanks;rewrite count_occ_repeat_eq by reflexivity;exact H.
Qed.
Lemma few k t : count t<=k -> use observe k ∙ iterated k t (use origin k) =ᵝ @lift_closed n Bottom.
Proof.
 intro H;etransitivity;[apply readout|]. etransitivity;[apply congruent,iterates|].
 pose proof(@below n (count t)(repeat false k)) as B;rewrite repeat_length in B;apply B. unfold blanks;rewrite count_occ_repeat_eq by reflexivity;exact H.
Qed.
Lemma ticks_append k a b (u:tm) : ticks k a(ticks k b u)=ticks k(a+b)u.
Proof. induction a;cbn;congruence. Qed.
Lemma fork_result k f y : k=count f -> 0<count y ->
 use observe k ∙ iterated k f (iterated k y (use origin k)) =ᵝ @lift_closed n Top.
Proof.
 intros -> H;set(k:=count f). etransitivity;[apply readout|]. transitivity
 (@probe n (repeat false k)(ticks k(count f+count y)(use origin k))).
 - apply congruent;etransitivity;[apply iterates|]. rewrite <-ticks_append.
   generalize(count f);intro j;induction j;cbn;[apply iterates|apply tick_congruent,IHj].
 - replace k with(length(repeat false k)) at 2 by apply repeat_length.
   apply saturated. unfold blanks;rewrite count_occ_repeat_eq by reflexivity;unfold k;lia.
Qed.
End Open.
Print Assumptions many.
Print Assumptions few.
Print Assumptions fork_result.
