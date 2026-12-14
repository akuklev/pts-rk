(** Applying the collision theorem to the very transition table used by
    the six-state Nil separator. Only the rejecting and accepting sink
    states are required to be distinguishable. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectPremise Require Import Small.
From DirectAlgebra Require Import Rigidity.
Import Core CommonCodes Structural.

Definition transition (f l r:closed_term) := app(app f l)r.

Theorem no_small_table A f (s:nat -> closed_term) : Typed ε A (𝓤 0) ->
 Typed ε f (Arrow A (Arrow A A)) -> (forall i,i<6 -> Typed ε (s i) A) ->
 (forall i j,i<6 -> j<6 -> transition f (s i)(s j) =ᵝ s(Small.delta i j)) ->
 (~s 4 =ᵝ s 5) -> False.
Proof.
 intros low typed states law apart.
 assert (move:forall i j k, i<6 -> j<6 -> k<6 -> s i =ᵝ s j ->
                   s(Small.delta i k) =ᵝ s(Small.delta j k)).
 { intros i j k I J K E;transitivity(transition f(s i)(s k));[symmetry;auto|].
   transitivity(transition f(s j)(s k));[apply beta_app;[apply beta_app;[reflexivity|exact E]|reflexivity]|auto]. }
 assert (different:~s 2 =ᵝ s 3).
 { intro E;apply apart;exact (move 2 3 3 ltac:(repeat constructor) ltac:(repeat constructor) ltac:(repeat constructor) E). }
 set (g:=app f(s 0)).
 assert (row:forall i,i<6 -> app g(s i) =ᵝ s(Small.delta 0 i)) by
    (intros;apply law;auto;repeat constructor).
 assert (same:app g(s 2) =ᵝ app g(s 3)).
 { transitivity (s 5);[apply (row 2)|symmetry;apply (row 3)];repeat constructor. }
 assert (fixed:forall z w,app g z =ᵝ app g w).
 { eapply (Rigidity.collision A g (s 2)(s 3));try assumption.
   - unfold g;eapply arrow_application;[exact typed|apply states;repeat constructor].
   - apply states;repeat constructor.
   - apply states;repeat constructor. }
 assert (merge:s 1 =ᵝ s 5).
 { transitivity (app g(s 0));[symmetry;apply (row 0);repeat constructor|].
   transitivity (app g(s 2));[apply fixed|apply (row 2);repeat constructor]. }
 assert (two:s 2 =ᵝ s 5) by
   exact (move 1 5 0 ltac:(repeat constructor) ltac:(repeat constructor) ltac:(repeat constructor) merge).
 apply apart;exact (move 2 5 3 ltac:(repeat constructor) ltac:(repeat constructor) ltac:(repeat constructor) two).
Qed.
Print Assumptions no_small_table.
