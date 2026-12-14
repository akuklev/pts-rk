(** Each standard d gives one EA theorem, uniform in every certificate
    number and model width.  Registers 0..7 are the four width/table
    pairs (raw, six-rule, labels, degree); 8..10 are key, subject, marks. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticTermTowerBounds ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticCallSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Bank Payload.
From ManuscriptSeedEntry Require Entry OpenState.
From ManuscriptProbeSeed Require Seed.
From ManuscriptProbeTelescope Require ClosedProbe.
From ManuscriptProbeEntry Require ProbeApplication.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptArithmeticTyping Require HeadFacts GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDegreeDescent Require DegreeCaps.
From Pi1Limits Require FixedDegreePass.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation num := ArithmeticTreeCodes.numeral.
Local Abbreviation L := and_left.
Local Abbreviation R := and_right.

Definition intake d (a : env) :=
 And (Bank.models a)
 (And (RawViews.sc (a 0) (a 1) Zero (a 9))
 (And (RawViews.sc (a 0) (a 1) Zero (a 10))
 (And (CertificateLabels.paired (a 4) (a 5) (a 2) (a 3) Zero HeadFacts.empty HeadFacts.empty
         (a 8) (a 9) (a 10) ProbeApplication.bottom (Succ Zero))
      (DegreeCaps.cap (a 6) (a 7) (a 9) (a 10) (num d) (num d))))).

(** A single input digit z majorizing the four widths pays for introducing
    the fresh-variable probe and all d passes. Table contents and the
    certificate number do not occur in the iteration count. *)
Lemma room_at_width d G V W C Lw z
 (six : derives G (Le V z)) (raw : derives G (Le W z))
 (caps : derives G (Le C z)) (labels : derives G (Le Lw z)) :
 derives G (Le (FixedDegreePass.budget d (OpenState.budget (Entry.total V W W C Lw)))
   (ArithmeticTermTowerBounds.iterate (d * 2048 + 1298) z)).
Proof.
 rewrite FixedDegreePass.budget_height,ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.monotone.
 exact (Entry.total_height G V W W C Lw z six raw raw caps labels).
Qed.

Theorem exclude d G a (src : derives G (intake d a)) : derives G Bot.
Proof.
 pose (M := L _ _ _ src). pose (W := R _ _ _ src). pose (H := R _ _ _ W).
 pose (E := R _ _ _ H). pose (both := L _ _ _ E).
 pose (six := L _ _ _ (R _ _ _ M)). pose (raw := L _ _ _ M).
 pose (lab := L _ _ _ (R _ _ _ (R _ _ _ M))). pose (cap := R _ _ _ (R _ _ _ (R _ _ _ M))).
 pose (seed := Entry.construct G (a 2)(a 3)(a 0)(a 1)(a 0)(a 1)(a 6)(a 7)(a 4)(a 5)
    (a 8)(a 9)(a 10)(num d) raw six (L _ _ _ both) raw cap lab
    (and_intro _ _ _ (L _ _ _ W) (and_intro _ _ _ (L _ _ _ H)
      (and_intro _ _ _ (R _ _ _ E) (R _ _ _ both))))).
 eapply (OpenState.use _ _ _ _ _ _ Bot seed);intros J f mv b sizes opened.
 rewrite ArithmeticCallSyntax.numeral_rename in opened.
 eapply (FixedDegreePass.run d J (OpenState.params (num d)) b _ _ _ _).
 - intros [|[|[|[|[|i]]]]] lt;try lia;reflexivity.
 - apply reflexive.
 - constructor.
   + exact sizes.
   + exact (L _ _ _ opened).
   + exact (L _ _ _ (R _ _ _ opened)).
   + exact (L _ _ _ (R _ _ _ (R _ _ _ opened))).
   + exact (R _ _ _ (R _ _ _ (R _ _ _ opened))).
Qed.

(** The bound is supplied by the producer and may depend on the input.
    All eleven selected numbers, including table codes, are bounded by it. *)
Definition certificate d room := locals 11 room (intake d Var) [] (fun _ => Zero).

Lemma unpack_matrix d a e : call (intake d Var) (front 11 a) e = intake d a.
Proof.
 unfold call,intake;cbn [subst_formula];rewrite Bank.models_sub.
 unfold RawViews.sc,CertificateLabels.paired,CertificateLabels.row,GradeInduction.typed,DegreeCaps.cap.
 cbn [subst_formula];rewrite !fact_subst.
 cbn [map];rewrite ArithmeticCallSyntax.numeral_subst;reflexivity.
Qed.

Lemma bounded_certificate d room : bounded (certificate d room).
Proof.
 apply locals_bounded,bounded_and;[apply Bank.models_small|].
 unfold RawViews.sc,CertificateLabels.paired,CertificateLabels.row,GradeInduction.typed,DegreeCaps.cap.
 repeat first [apply fact_bounded|apply bounded_and].
Qed.

Theorem put d G a room (fits : forall i, i < 11 -> derives G (Le (a i) room))
 (rows : derives G (intake d a)) : derives G (certificate d room).
Proof.
 apply (introduce _ 11 _ _ [] _ a fits).
 rewrite app_nil_r,unpack_matrix;exact rows.
Qed.

Theorem reject d G room (src : derives G (certificate d room)) : derives G Bot.
Proof.
 eapply (eliminate _ 11 _ _ [] _ Bot src);intros J f mv a fits rows.
 rewrite app_nil_r,unpack_matrix in rows;exact (exclude d J a rows).
Qed.

Definition sentence d := All (Not (certificate d (Var 0))).

Lemma sentence_closed d f : subst_formula f (sentence d) = sentence d.
Proof.
 unfold sentence,Not;cbn [subst_formula];unfold certificate;rewrite locals_sub;reflexivity.
Qed.

Theorem universal d : derives [] (sentence d).
Proof. apply all_intro,imp_intro;eapply reject;apply here. Qed.

(** A symbolic counterdiagram may select its own room. The degree is
    chosen outside this deduction, before any object-language witnesses. *)
Theorem from_counterdiagram d G error room
 (build : derives (error :: G) (certificate d room)) : derives G (Not error).
Proof. apply imp_intro;exact (reject d _ room build). Qed.

Print Assumptions from_counterdiagram.
Print Assumptions room_at_width.
Print Assumptions sentence_closed.
Print Assumptions exclude.
Print Assumptions put.
Print Assumptions bounded_certificate.
Print Assumptions universal.
