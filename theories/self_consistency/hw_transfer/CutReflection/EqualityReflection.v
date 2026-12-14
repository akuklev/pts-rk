(** On universal closures of individual variable equations, a canonical
    classifier at even one stage determines an EA proof on either cut. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories EAInterpretation HSetSemantics HFiniteMarginSemantics.
From CutTransfer Require Ground Transfer.
From PTSrk.Combinatory Require NativeCanonicity.
Import ListNotations.
Local Open Scope nat_scope.

Definition equation n i j := hfm_prefix n (Eq (Var i) (Var j)).
Lemma theorem_on cut n i (ok : formula_wf TEA cut=true) :
 Provable TEA (RelationalInterpretation.translate (ea_arithmetic_interpretation cut) (equation n i i)).
Proof.
 induction n as [|n ih].
 - exact (D_Ax (LEqRefl (Var i)) eq_refl).
 - apply D_Gen. eapply D_MP.
   + refine (D_Ax (LK _ _) _). unfold axiom_formula, guard.
     cbn [raw_axiom formula_wf].
     rewrite (provable_language ih), ok. reflexivity.
   + exact ih.
Qed.

Lemma separates (classic : h_classical) n i j (hi:i<n) (hj:j<n)
    (different:i<>j) m b : Transfer.closed_at (Transfer.classifier (equation n i j) m b) -> False.
Proof.
 intros [t typed]. set (xs:=seq 0 n).
 assert (len:length xs=n) by apply seq_length.
 assert (scope:scoped (length xs) (Eq (Var i) (Var j))=true).
 { cbn; rewrite len. apply Bool.andb_true_iff;split;now apply Nat.ltb_lt. }
 assert (no:~ predicate_arithmetic_denote (Ground.assignment xs) (Eq (Var i) (Var j))).
 { change (N.of_nat (nth i xs 0) <> N.of_nat (nth j xs 0)).
   unfold xs;rewrite !seq_nth by assumption. intro same; apply different.
   exact (Nat2N.inj _ _ same). }
 assert (root:Ground.sentence xs (Eq (Var i)(Var j))=equation n i j).
 { unfold Ground.sentence,equation;now rewrite len. }
 rewrite <-root in typed.
 exact (NativeCanonicity.NativeCanonicity.void_empty _
   (@Ground.application classic m b xs (Eq (Var i)(Var j)) (B_Eq _ _) eq_refl scope no t typed)).
Qed.

Theorem from_stage (classic:h_classical) n i j (hi:i<n) (hj:j<n) m b
 (inhabitant:Transfer.closed_at (Transfer.classifier (equation n i j) m b)) :
 Provable TEA (ea_superexp_translation (equation n i j)) /\
 Provable TEA (ea_double_superexp_translation (equation n i j)).
Proof.
 destruct (Nat.eq_dec i j) as [->|ne].
 - split; apply theorem_on;reflexivity.
 - exfalso;exact (@separates classic n i j hi hj ne m b inhabitant).
Qed.
Print Assumptions separates.
Print Assumptions from_stage.
