(** Name the finite room by a single standard natural, independent of all
    object variables. Fresh variables set to zero can be eliminated since
    the requested answer commutes with weakening. *)
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticEquality
 ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticCallSyntax.
From ManuscriptRoundPropagation Require Actions.
From Pi1Limits Require Export FixedDegreeQuoteRoom.

Definition value t := term_value (fun _=>0) t.
Definition zeros G k := forall i, i<k -> derives G (Eq (Var i) Zero).
Lemma evaluate t : forall G k, ArithmeticClauseFormula.term_bound t<=k ->
 zeros G k -> derives G (Eq t (numeral(value t))).
Proof.
 induction t;intros G k size eqs;cbn [ArithmeticClauseFormula.term_bound] in size.
 - apply eqs;lia.
 - apply eq_reflexivity.
 - apply ArithmeticEquality.successor, (IHt G k);assumption.
 - eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.addition;[apply (IHt1 G k)|apply (IHt2 G k)];auto;lia|
    apply ArithmeticNumeralDeductions.add].
 - eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.multiplication;[apply (IHt1 G k)|apply (IHt2 G k)];auto;lia|
    apply ArithmeticNumeralDeductions.multiply].
 - eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.exponential,(IHt G k);assumption|
    apply ArithmeticNumeralExponent.power].
Qed.

Definition stable P := forall b:env, shift_formula(P b)=P(mapped shift_term b).
Definition local k P size := forall G b, derives G (Bank.models b) ->
 widths G b (numeral size) -> zeros G k -> derives G(P b).

Lemma remove k P size (closed_rows:stable P) (write:local k P size) :
 forall G b, derives G(Bank.models b) -> widths G b (numeral size) -> derives G(P b).
Proof.
 induction k as [|k ih].
 - intros;apply write;try assumption;intros i h;lia.
 - apply ih. intros G b models fits previous.
   eapply ex_elim with (A:=Eq (Var 0) Zero).
   + apply (ex_intro _ _ Zero),eq_reflexivity.
   + rewrite closed_rows. apply write.
     * apply under. pose proof (renaming _ _ S models) as m;rewrite Actions.models_ren in m;exact m.
     * intros i pos;apply under. pose proof (renaming _ _ S (fits i pos)) as h.
       cbn [rename_formula] in h;rewrite ArithmeticCallSyntax.numeral_rename in h;exact h.
     * intros [|i] pos;[apply here|apply under;exact(renaming _ _ S(previous i ltac:(lia)))].
Qed.

Definition fixed {P} (job:port P) (closed_rows:stable P) :
 { size:nat & forall G b, derives G(Bank.models b) -> widths G b (numeral size) -> derives G(P b) }.
Proof.
 destruct job as [fee issue]. exists (value fee).
 eapply (remove (ArithmeticClauseFormula.term_bound fee) _ _ closed_rows).
 intros G b models fits zeros0. apply issue;[exact models|].
 intros i pos;eapply left_equality;[apply ArithmeticEquality.symmetry;apply (evaluate _ _ _ (PeanoNat.Nat.le_refl _) zeros0)|apply fits,pos].
Defined.
Print Assumptions fixed.
