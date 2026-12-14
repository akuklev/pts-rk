(** Even adjoining both preorder laws to R leaves the guarded product law
    independent. The extra point lies above every numeral; its square is 0. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require DirectRCountermodel.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require FirstOrderModel GoodObservation.
Import ListNotations FirstOrder FunctionalSyntax.
Module C := DirectRCountermodel.SourceCountermodel.
Module V := FirstOrderModel.
Unset Implicit Arguments.

Definition order (x y:C.point) := match x,y with
 | Some i,Some j => i<=j | None,Some _ => False | _,None => True end.
Definition model := V.Build_structure C.point C.zero C.successor C.addition C.multiplication eq order.
Lemma congruence : V.congruence model.
Proof. constructor;cbn;intros;subst;reflexivity. Qed.
Lemma numerals n k v : @V.term_at model n v (numeral k)=Some k.
Proof. induction k;[reflexivity|change (C.successor (V.term_at model v (numeral k))=Some (S k));now rewrite IHk]. Qed.
Lemma disjoin n v xs (p:formula n) : In p xs -> V.formula_at model v p ->
 V.formula_at model v (flat_disjunction xs).
Proof. induction xs;cbn [In flat_disjunction fold_right neg V.formula_at];intros;intuition congruence. Qed.
Lemma schemes n p (rule:@axiom n p) v : V.formula_at model v p.
Proof.
 destruct rule.
 - cbn [V.formula_at V.term_at];rewrite !numerals;reflexivity.
 - cbn [V.formula_at V.term_at];rewrite !numerals;reflexivity.
 - cbn [neg V.formula_at];rewrite !numerals;cbn;congruence.
 - intros x le. change (order x (V.term_at model (V.extend model v x) (numeral k))) in le.
   rewrite numerals in le. destruct x as [i|];[|contradiction].
   eapply disjoin with (p:=equal (variable fzero) (numeral i)).
   + apply in_map_iff;exists i;split;[reflexivity|apply in_seq;cbn in le;lia].
   + cbn [V.formula_at V.term_at];rewrite numerals;reflexivity.
 - intro x. destruct x as [i|].
   + destruct (PeanoNat.Nat.le_ge_cases i k) as [lo|hi].
     * eapply disjoin;[left;reflexivity|];cbn [V.formula_at V.term_at];rewrite numerals;exact lo.
     * eapply disjoin;[right;left;reflexivity|];cbn [V.formula_at V.term_at];rewrite numerals;exact hi.
   + eapply disjoin;[right;left;reflexivity|];cbn [V.formula_at V.term_at];rewrite numerals;exact I.
Qed.
Definition refl_law : formula 0 := universal (less_equal (variable fzero) (variable fzero)).
Definition trans_law : formula 0 := universal (universal (universal
 (implication (less_equal (variable (fsucc(fsucc fzero))) (variable (fsucc fzero)))
 (implication (less_equal (variable (fsucc fzero)) (variable fzero))
 (less_equal (variable (fsucc(fsucc fzero))) (variable fzero)))))).
Theorem outside_preorder (classic:forall P:Prop,~~P->P) :
 ~ derives [refl_law;trans_law] GoodObservation.law.
Proof.
 intro pr. assert (v:Fin 0->C.point) by (intro i;inversion i).
 assert (hs:V.respects model v [refl_law;trans_law]).
 { intros p [<-|[<-|[]]].
   - intros [x|];[apply PeanoNat.Nat.le_refl|exact I].
   - intros [x|] [y|] [z|];cbn;tauto || lia. }
 destruct (V.sound model congruence schemes classic _ _ pr v hs None None) as [eq|absurd].
 - discriminate.
 - exact absurd.
Qed.
Print Assumptions outside_preorder.
