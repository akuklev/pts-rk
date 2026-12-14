(** Write the six-rule proof number of the given standard judgment.
    The original model supplies the dependent cut, and a conversion
    stores the signed certificate carried by that very judgment. *)
From Equations Require Import Equations.
From PTSrk.SelfConsistency Require Import CertificateSerialization ArithmeticRawSubstitutionModelSyntax.
From ManuscriptArithmeticEquations Require Agreement AgreementBounds AgreementScope AgreementLiteralValues.
From ManuscriptArithmeticTyping Require AgreementConversion.
From Pi1Limits Require Export FixedDegreeQuoteSyntax.

Definition dependent_cut n (B:expr(S n))(u:expr n) :
 port(rawrow Substitute [Zero;SixCode.wire u;SixCode.wire B;SixCode.wire(single B u)]).
Proof.
 assert (full(single B u)=Syntax.subst(full B)(full u)).
 { unfold single,Syntax.subst;rewrite full_sub;apply replace_ext;intro i;dependent elimination i;reflexivity. }
 unfold SixCode.wire;rewrite H. pose (job:=RawServices.beta n (full B)(full u)).
 exists (RawServices.price job);intros G b m h.
 exact (RawServices.issue job _ _ _ (rawmodel G b m)(h 0 ltac:(cbn;auto))).
Defined.

Definition signed n (A B:expr n)(e:conv A B) :
 port(sixrow(TypingProgram.raw_eq (numeral n)(literal(encode_equality(proj1_sig e)))(SixCode.erased A)(SixCode.erased B))).
Proof.
 pose (bits:=AgreementBounds.certificate_bits(encode_equality(proj1_sig e))).
 pose (six:=Agreement.limit n bits).
 pose (raw:=ArithmeticRawSubstitutionModelSyntax.target(AgreementScope.scope_width(Agreement.ambient n bits + bits))).
 using_jobs constr:((room six,(room raw,tt))).
 eapply (AgreementConversion.conversion_row _ _ _ _ _ n bits n A B e (PeanoNat.Nat.le_refl _) (PeanoNat.Nat.le_refl _)).
 - match goal with H:widths _ _ six |- _ => exact(H 2 ltac:(cbn;auto)) end.
 - apply sixmodel;assumption.
 - apply AgreementLiteralValues.original_rows_from_model;[apply rawmodel;assumption|].
   match goal with H:widths _ _ raw |- _ => exact(H 0 ltac:(cbn;auto)) end.
Defined.

Definition realize n D s T g (J:@judgment n D s T g) : port(sixrow(SixCode.quoted J)).
Proof.
 induction J as [n D i|n D i|n D a b A B|n D a b A t B body ih|n D a b A B f u fn left arg right|n D t A B a old ih edge].
 - physical TypingProgram.ax_var constr:(data(ScopedEvaluation.ax_var D i))
     constr:((telescope_row n D,(grade_row n D i,(number_job(fin_number i),(lookup_job n D i,tt)))));premises.
 - physical TypingProgram.ax_sort constr:(data(ScopedEvaluation.ax_sort D i))
     constr:((telescope_row n D,(number_job i,tt)));premises.
 - physical TypingProgram.ax_pi constr:(data(ScopedEvaluation.ax_product D a b A B))
     constr:((telescope_row n D,(erasure n A,(erasure (S n) B,(number_job a,(number_job b,
        (max_job (S a) b,(number_job(ScopedEvaluation.rank a b),tt))))))));premises.
 - physical TypingProgram.intro_lam constr:(data(ScopedEvaluation.intro_abs D a b A t B body))
     constr:((ih,(number_job a,(number_job b,(max_job (S a) b,tt)))));premises.
 - physical TypingProgram.elim_app constr:(data(ScopedEvaluation.elim_app D a b A B f u fn arg))
     constr:((left,(right,(number_job a,(number_job b,(max_job (S a) b,(dependent_cut n B u,tt)))))));premises.
 - physical TypingProgram.conversion constr:(data(ScopedEvaluation.convert old edge))
     constr:((ih,(erasure n A,(erasure n B,(signed n A B edge,tt)))));premises.
Defined.
Print Assumptions realize.
