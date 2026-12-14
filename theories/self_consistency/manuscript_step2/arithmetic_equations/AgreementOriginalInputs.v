(** What remains of the original-checker supply for conversion. Allocate the
    small scope model inside EA, and reuse the actual raw substitution
    totality theorem in the caller's larger table. Only identification of the
    returned literal contractum remains as a proof obligation. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmetic ElementaryArithmeticSyntax
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticExistingRawSubstitution
 ArithmeticRawSubstitutionModelSyntax ArithmeticOriginalModelExistence ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticDigitBounds ArithmeticRawSubstitutionBounds ArithmeticCallArguments ArithmeticCallSyntax ArithmeticSubstitutionFunctionality.
From ManuscriptArithmeticEquations Require Import Agreement AgreementScope AgreementNames.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation sh:=shift_term.
Lemma literal_ren c f : rename_term f (literal c)=literal c.
Proof. induction c;cbn [literal];[apply ArithmeticCallSyntax.numeral_rename|rewrite ArithmeticCallSyntax.pair_rename,IHc1,IHc2;reflexivity]. Qed.

Definition output_branch W R u b:=And (Le (Var 0) (sh W))
 (fact (sh R) (Succ (sh W)) Substitute [Zero;sh u;sh b;Var 0]).
Definition identifies J W R u b z:=derives (output_branch W R u b::map shift_formula J) (Eq (Var 0) (sh z)).
Definition named_from_result J W R u b z
 (result:derives J (ArithmeticExistingRawSubstitution.result W R Zero u b))
 (identify:identifies J W R u b z) :
 derives J (fact R (Succ W) Substitute [Zero;u;b;z]).
Proof.
 eapply ex_elim;[exact result|]. unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact identify|].
 apply and_right with (A:=Le (Var 0) (sh W));apply ArithmeticLogicalDeductions.here.
Defined.
Lemma identified_if_named J W R u b z (M:derives J (model W R (Succ W)))
 (named:derives J (fact R (Succ W) Substitute [Zero;u;b;z])) : identifies J W R u b z.
Proof.
 pose proof (renaming _ _ S M) as m0;rewrite model_rename in m0.
 pose proof (renaming _ _ S named) as n0;rewrite fact_rename in n0;cbn [map rename_term] in n0.
 unfold identifies. apply (ArithmeticSubstitutionFunctionality.substitution_unique _ (sh W) (sh R) Zero (sh u) (sh b) (Var 0) (sh z)).
 - apply ArithmeticLogicalDeductions.under;exact m0.
 - apply and_right with (A:=Le (Var 0) (sh W));apply ArithmeticLogicalDeductions.here.
 - apply ArithmeticLogicalDeductions.under;exact n0.
Defined.

Section Inputs.
Variables (J:list formula) (W R:term) (D F:nat).
Let seed:=scope_width (D+F).
Context (target:derives J (model W R (Succ W)))
 (service:derives J (Le (ArithmeticRawSubstitutionModelSyntax.target seed) W)).
Lemma beta_exists n (b:Term nat (S n)) (u:Term nat n)
 (depth:n<D) (body:code_size (encode_term b)<=F) (argument:code_size (encode_term u)<=F) :
 derives J (ArithmeticExistingRawSubstitution.result W R Zero (quoted_term u) (quoted_term b)).
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model J seed (Succ seed))|].
 unfold shift_formula;rewrite ArithmeticExistingRawSubstitution.result_rename.
 unfold quoted_term;rewrite !literal_ren;cbn [rename_term].
 match goal with |- derives (?h::_) _=>pose (small:=and_right _ _ _ (ArithmeticLogicalDeductions.here (map shift_formula J) h)) end.
 pose proof (renaming _ _ S target) as M;rewrite model_rename in M.
 pose proof (renaming _ _ S service) as V;cbn [rename_formula] in V;rewrite ArithmeticRawSubstitutionModelSyntax.target_rename in V.
 assert (fixed:sh seed=seed) by (unfold sh,seed,scope_width;apply ArithmeticCallSyntax.numeral_rename).
 assert (price:derives (map shift_formula J) (Le seed (sh seed))) by (rewrite fixed;apply ArithmeticOrderDeductions.reflexive).
 eapply (ArithmeticExistingRawSubstitution.construct _ (sh seed) (Var 0) (sh W) (sh R) (numeral n));
 [exact small|apply ArithmeticLogicalDeductions.under;exact M|apply ArithmeticLogicalDeductions.under;exact V| | |apply ArithmeticOrderDeductions.zero].
 - exact (scope_row _ (D+F) _ _ small (ArithmeticLogicalDeductions.under _ _ _ price) n u ltac:(lia)).
 - exact (scope_row _ (D+F) _ _ small (ArithmeticLogicalDeductions.under _ _ _ price) (S n) b ltac:(lia)).
Defined.

Local Lemma scope_allowance : derives J (Le seed W).
Proof.
 pose (O:=ArithmeticRawSubstitutionModelSyntax.offsets seed).
 eapply ArithmeticOrderDeductions.transitive;[|exact service].
 eapply ArithmeticOrderDeductions.transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply ArithmeticOrderDeductions.transitive;[exact (ArithmeticCallBounds.call_field J Substitute [seed;Zero;seed;seed] 0)|].
 apply (ArithmeticRawSubstitutionBounds.call_bound J seed O);
   [apply ArithmeticOrderDeductions.reflexive|apply ArithmeticOrderDeductions.zero|
    apply ArithmeticOrderDeductions.reflexive|apply ArithmeticRawSubstitutionBounds.input_envelope].
Defined.

Theorem original_inputs
 (identify:forall n (b:Term nat (S n)) (u:Term nat n), n<D ->
   code_size (encode_term b)<=F -> code_size (encode_term u)<=F ->
   identifies J W R (quoted_term u) (quoted_term b) (quoted_term (subst b u))) :
 original_rows J R (Succ W) D F.
Proof.
 constructor.
 - intros n t N B;apply (scope_row J (D+F) W R target scope_allowance);lia.
 - intros n b u N B U;exact (named_from_result J W R _ _ _ (beta_exists n b u N B U) (identify n b u N B U)).
Defined.
End Inputs.
Print Assumptions beta_exists.
Print Assumptions original_inputs.
