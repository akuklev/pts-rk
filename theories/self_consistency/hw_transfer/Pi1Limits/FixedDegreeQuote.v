(** Standard uncompressed argument, at its own classifier and grade.
    Read the dependent pair in the metatheory before taking a receiver. *)
From PTSrk Require Import -(notations) Context.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticTermTowerBounds.
From ManuscriptWeakHead Require OriginalEndpoint.
From ManuscriptHigherApplication Require BudgetShift.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptArithmeticTyping Require GradeInduction.
From ManuscriptSourceDecoration Require SourceCut Regular Formation Elaboration Coherence SourcePass.
From Pi1Limits Require Import FixedDegreeQuoteSix FixedDegreeQuoteCap FixedDegreeQuoteNumeral FixedDegreeQuoteNative.

Section Input.
Context {s T:expr 0} {g:nat} (J:judgment ScopedEvaluation.empty s T g).
Definition stamp := FixedDegreeQuoteCap.degree (select J).
Definition packet d (b:env) :=
 And (RawViews.sc(b 0)(b 1) Zero (SixCode.wire s))
 (And (RawViews.sc(b 0)(b 1) Zero (Quotation.labelled J))
 (And (CertificateLabels.paired (b 4)(b 5)(b 2)(b 3) Zero (atom GEmpty)(atom GEmpty)
        (SixCode.certificate J)(SixCode.wire s)(Quotation.labelled J)(SixCode.wire T)(numeral g))
      (DegreeCaps.cap (b 6)(b 7)(SixCode.wire s)(Quotation.labelled J)(numeral d)(numeral d)))).

Lemma stable_packet d : stable(packet d).
Proof.
 intro b;unfold packet,RawViews.sc,CertificateLabels.paired,GradeInduction.typed,CertificateLabels.row,
 DegreeCaps.cap,shift_formula;cbn [rename_formula];rewrite !fact_rename.
 unfold mapped,shift_term;cbn [map]. unfold SixCode.wire,Quotation.labelled.
 rewrite !AgreementOriginalInputs.literal_ren,!ArithmeticCallSyntax.numeral_rename.
 pose proof (BudgetShift.certificate _ _ _ _ _ J) as eqkey.
 unfold BudgetShift.closed,shift_term in eqkey;now rewrite eqkey.
Qed.

Definition labels_job : port(fun b=> CertificateLabels.row (b 4)(b 5)(SixCode.certificate J)(Quotation.labelled J)).
Proof. exists (Quotation.cost J);intros G b m h;apply (Quotation.realize _ _ _ _ _ _ _ _ J (labmodel G b m));
 exact (h 4 ltac:(cbn;auto)). Defined.

Definition rooms d (fits:stamp<=d) : port(packet d).
Proof.
 using_jobs constr:((scope_job 0 (full s),(scope_job 0 (labels(select J)),
    (FixedDegreeQuoteSix.realize _ _ _ _ _ J,(labels_job,(FixedDegreeQuoteCap.realize _ (select J) d fits,tt)))))).
 apply and_intro;[assumption|apply and_intro;[assumption|apply and_intro;[apply and_intro;assumption|]]].
 match goal with H:derives _ (capped _ _ _) |- _ => unfold capped,full_wire in H;rewrite selected_subject in H;exact H end.
Defined.

Definition at_degree d (fits:stamp<=d) :
 {size:nat & forall G b, derives G(Bank.models b) -> widths G b (numeral size) -> derives G(packet d b)} :=
 fixed (rooms d fits) (stable_packet d).
End Input.

Record argument (t A:Term nat 0) : Type := {
 subject : expr 0; classifier : expr 0; grade : nat;
 original_subject : OriginalEndpoint.forget subject = t;
 original_classifier : OriginalEndpoint.forget classifier = A;
 six : judgment ScopedEvaluation.empty subject classifier grade
}.

Definition from_explicit t A (p:SourceCut.E.typ Context.ε t A) : argument t A.
Proof.
 destruct (Regular.regular p) as [g F].
 refine (Build_argument _ _ (Coherence.tag p)(Coherence.tag F) g
    (SourcePass.source_subject _ _ _ _ p)(SourcePass.source_subject _ _ _ _ F) _).
 exact (Elaboration.lift_typing _ _ _ _ p _ (fun i=>match i with end) g F).
Defined.

Theorem from_native (forward_step:FixedDegreeQuoteNative.typed_sort_step) t A :
 @Typing.typ nat Ranks.RankSorts 0 Context.ε t A -> inhabited(argument t A).
Proof. intro t0;destruct(FixedDegreeQuoteNative.explicit_from_native forward_step _ _ _ _ t0 SourceCut.E.wf_empty)
 as [p];exact (inhabits(from_explicit _ _ p)). Qed.

Print Assumptions at_degree.
Print Assumptions from_explicit.
Print Assumptions from_native.
