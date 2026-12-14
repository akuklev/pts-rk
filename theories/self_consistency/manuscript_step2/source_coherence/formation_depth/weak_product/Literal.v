(** Price and construct both raw operations for the open product instance
    from the original checker model alone. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionModelSyntax
 ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptWeakHead Require PassMachine.
From ManuscriptSourceDecoration Require Coherence.
From ManuscriptArithmeticDecoration Require OriginalRows.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticEquations Require Agreement AgreementNames AgreementScope AgreementLiteralValues.
From ManuscriptWeakProduct Require Example Actions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation wire p := (literal (OriginalRows.wire p)).
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Definition sum := fold_right Add Zero.
Lemma field G xs j : derives G (Le (nth j xs Zero) (sum xs)).
Proof.
 revert j; induction xs as [|x xs rest]; intros [|j]; cbn [sum fold_right nth].
 - apply reflexive.
 - apply reflexive.
 - apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive; [apply rest|apply ArithmeticDigitBounds.extend_left].
Qed.
Definition fields i k := map nc [i;k;0;2;0;2;1;2].
Definition terms i k := Nat.max (code_size (OriginalRows.wire (Example.body i)))
                                (code_size (OriginalRows.wire (Example.argument k))).
Definition digits k := 4 + code_size (encode_nat k).
Definition fees i k := [Workspace.price (sum (fields i k)); AgreementScope.scope_width (digits k);
 ArithmeticRawSubstitutionModelSyntax.target (AgreementScope.scope_width (2 + terms i k))].
Definition price i k := sum (fees i k).
Definition rows W R i k :=
 And (row W R Shift [Zero;wire (Example.argument k);wire (Example.raised_proof i k)])
     (row W R Substitute [Zero;wire (Example.argument k);wire (Example.body i);
                          wire (Example.independent i k)]).
Theorem construct J W R i k (raw : derives J (model W R (Succ W)))
 (room : derives J (Le (price i k) W)) : derives J (rows W R i k).
Proof.
 pose (pay := fun j => transitive _ _ _ _ (field J (fees i k) j) room).
 pose (natural := AgreementScope.natural_row J (digits k) W R raw (pay 1)).
 assert (num : forall m, code_size (encode_nat m) <= digits k ->
    derives J (row W R Natural [nc m;numeral m])) by exact natural.
 apply and_intro.
 - apply (Actions.lift J W R (sum (fields i k)) (fun j => nth j (fields i k) Zero)
            raw (pay 0) (field J (fields i k)) (numeral k) Zero (numeral 2)).
   + apply (num k); unfold digits; lia.
   + apply (num 0); change (1 <= 4 + code_size (encode_nat k)); lia.
   + apply (num 2); change (3 <= 4 + code_size (encode_nat k)); lia.
   + apply (num 1); change (1 <= 4 + code_size (encode_nat k)); lia.
   + apply (num 2); change (3 <= 4 + code_size (encode_nat k)); lia.
 - pose (inputs := AgreementLiteralValues.original_rows_from_model J W R 2 (terms i k) raw (pay 2)).
   exact (Agreement.beta_substitution _ _ _ _ _ inputs 1
     (PassMachine.full (Coherence.tag (Example.body i)))
     (PassMachine.full (Coherence.tag (Example.argument k))) ltac:(lia)
     (Nat.le_max_l _ _) (Nat.le_max_r _ _)).
Qed.
Print Assumptions construct.
