(** Independent controls for the interface between chronological Gen and
    assignment validity. All constructors here are from original Hw. *)
From Stdlib Require Import Lists.List Arith.PeanoNat PArith.PArith NArith.NArith Lia.
From Hw Require Syntax Theories Hilbert BinaryCodec SyntaxCodec ProofCode HSetoidSemantics.
From AppendixA Require FiniteModel.
Import ListNotations.
Module H := Hw.Syntax.
Module B := Hw.BinaryCodec.
Module S := Hw.HSetoidSemantics.

Definition key p := Pos.to_nat (B.tree_code (SyntaxCodec.enc_formula p)).
Local Abbreviation bits p := (ProofCode.formula_bit_length p).

Lemma all_bits p : bits (H.All p) = 8 + bits p.
Proof. reflexivity. Qed.

Lemma fold_prefix bs a b :
 Pos.to_nat (fold_left B.push_bit bs a) + Pos.to_nat b * 2^length bs =
 Pos.to_nat (fold_left B.push_bit bs b) + Pos.to_nat a * 2^length bs.
Proof.
 revert a b; induction bs as [|x xs rec]; intros a b; [cbn;lia|].
 cbn [fold_left length Nat.pow]. specialize (rec (B.push_bit a x) (B.push_bit b x)).
 destruct x; cbn [B.push_bit] in rec |- *; rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO in rec; nia.
Qed.

Lemma all_price p : key (H.All p)=key p+437*2^(bits p).
Proof.
 pose (bs:=B.tree_bits (SyntaxCodec.enc_formula p)).
 change (Pos.to_nat (fold_left B.push_bit bs 438%positive) =
         Pos.to_nat (fold_left B.push_bit bs 1%positive) + 437*2^length bs).
 pose proof (fold_prefix bs 438%positive 1%positive) as delta.
 change (Pos.to_nat (fold_left B.push_bit bs 438%positive) + 1*2^length bs =
         Pos.to_nat (fold_left B.push_bit bs 1%positive) + 438*2^length bs) in delta.
 lia.
Qed.

Lemma gen_read prev i c :
 Hilbert.check_line (Theories.axiom_formula Theories.THFinite) prev
  (Hilbert.Line c (Hilbert.Gen i))=true <->
 exists p, nth_error prev i=Some p /\ c=H.All p.
Proof.
 cbn [Hilbert.check_line Hilbert.reason Hilbert.claim].
 destruct (nth_error prev i) as [p|] eqn:idx.
 - split; [intro ok; exists p; split; [reflexivity|symmetry;now apply H.formula_eqb_eq]|].
   intros [q [eq ->]]; inversion eq; subst; apply H.formula_eqb_refl.
 - split; [discriminate|intros [p [no _]];discriminate].
Qed.

Lemma single_assignment_breaks_gen :
 let M:=FiniteModel.model 1 in
 let rho:=fun _:nat=>FiniteModel.base 1 in
 let p:=H.Eq (H.Var 0) (H.Var 1) in
 S.hs_model M /\ S.hs_formula_denote M rho p /\ ~ S.hs_formula_denote M rho (H.All p).
Proof.
 cbn zeta. split; [apply FiniteModel.base_model|]. split; [reflexivity|].
 intro wrong. specialize (wrong (FiniteModel.box 1 1)).
 change (FiniteModel.box 1 1 = FiniteModel.base 1) in wrong.
 apply (f_equal (FiniteModel.val 1)) in wrong.
 rewrite FiniteModel.unbox in wrong by (vm_compute;lia).
 discriminate.
Qed.

(** A fixed finite numerical budget for new assignment IDs cannot serve an
    unbounded natural carrier when reading its head recovers the pushed value. *)
Lemma fixed_budget_misses (B:nat) (head:nat->nat) :
 exists x, forall id, id<=B -> head id<>x.
Proof.
 exists (S(fold_right Nat.max 0 (map head (seq 0 (S B))))).
 intros id within eq.
 assert(mem:In(head id)(map head(seq 0(S B)))) by (apply in_map,in_seq;lia).
 assert(bound:forall l y, In y l-> y<=fold_right Nat.max 0 l).
 { induction l as [|a l r];cbn;intros y h; [contradiction|].
   destruct h as [<-|h]; [apply Nat.le_max_l|eapply Nat.le_trans;[apply r;exact h|apply Nat.le_max_r]]. }
 specialize (bound _ _ mem); lia.
Qed.

Print Assumptions all_bits.
Print Assumptions all_price.
Print Assumptions gen_read.
Print Assumptions single_assignment_breaks_gen.
Print Assumptions fixed_budget_misses.
