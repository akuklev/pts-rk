(** The factor witness is the Euclidean quotient. A nonzero remainder
    refutes each candidate in the bound appearing in the original row. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import FiniteTable Language Certificates.
From ModelData Require Lookup.
From Pi1Limits Require Import GroundEmitRules GroundEmitArithmetic.
Import FirstOrder FunctionalSyntax GroundEmitRules.

Definition factor_at c i e := divisor c (address i e).
Definition quotient c b i e := b / factor_at c i e.
Definition remainder c b i e := b mod factor_at c i e.
Definition bit c b i e := remainder c b i e =? 0.

Lemma positive c i e : 0 < factor_at c i e.
Proof. unfold factor_at, divisor; lia. Qed.

Theorem division c b i e :
 b = quotient c b i e * factor_at c i e + remainder c b i e /\
 remainder c b i e < factor_at c i e.
Proof.
 pose proof (positive c i e).
 unfold quotient, remainder; split; [rewrite Nat.mul_comm; now apply Nat.div_mod|now apply Nat.mod_upper_bound].
Qed.

Lemma bit_exact c b i e : bit c b i e = true <-> Nat.divide (factor_at c i e) b.
Proof.
 unfold bit,remainder. rewrite Nat.eqb_eq. apply Nat.mod_divide. pose proof (positive c i e);lia.
Qed.

Definition from_division {n} G c b i e q r
 (split:b=q*factor_at c i e+r) (small:r<factor_at c i e) :
 @derives n G (Lookup.literal (r =? 0)
   (Lookup.row (numeral c) (numeral b) (numeral i) (numeral e))).
Proof.
 pose (v := Lookup.slots 0 c b i e).
 assert (view : @Lookup.row n (numeral c) (numeral b) (numeral i) (numeral e)
               = fm (names v) Lookup.template).
 { apply fm_ext; intros [|[|[|[|s]]]]; reflexivity. }
 rewrite view. destruct (r =? 0) eqn:ok; unfold Lookup.literal.
 - apply (put v 10 _ q),both.
   + apply le_yes. change (q <= b).
     pose proof (positive c i e);nia.
   + apply eq_yes. change (b = q * factor_at c i e).
     apply Nat.eqb_eq in ok;lia.
 - apply (bounded_excludes v 10 3); [discriminate|].
   intros j hj;apply eq_no. change (b <> j * factor_at c i e).
   apply Nat.eqb_neq in ok. destruct (Nat.le_gt_cases j q);nia.
Defined.

Definition cell {n} G c b i e :=
 @from_division n G c b i e (quotient c b i e) (remainder c b i e)
   (proj1 (division c b i e)) (proj2 (division c b i e)).


Print Assumptions cell.
