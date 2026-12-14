(** The signed part of a six-rule conversion at a physical pass receiver.
    All substitution services are locally allocated. The full Code and
    substitution donor has an independent, unrestricted width. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticOriginalModelExistence
 ArithmeticSourceModelWitnesses ArithmeticModelCarrier.
From ManuscriptPassSignedWalk Require Import RoundFunds.
From ManuscriptPassSignedWalk Require Frame Allocation Converted Install.
From ManuscriptPassCertificateCost Require Conversion.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassSignedCut Require PaidStep.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require RawWrites AnswerViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation env:=RoundLogic.env. Local Abbreviation acted f e:=(RoundLogic.mapped (rn f) e).
Local Abbreviation raw W R:= (model W R (Succ W)).
Local Abbreviation six V H W R:= (TypingProgram.model V R (Succ W) H).
From ManuscriptPassSignedWalk Require Import RoundInputs.
Lemma with_basis G e B (h:site G e) (basis_model:derives G (raw (basis (e 0)) B)):derives G (answer e).
Proof.
 pose (z:=setup e B).
 pose (fees:=fund G (e 0) (e 1) (e 2) (e 3) (e 4) B (e 5) (e 6) (e 11) (e 14)
   (original _ _ h) (syntax _ _ h) basis_model (destination _ _ h) (joint _ _ h) (old_raw _ _ h) (old_six _ _ h)).
 pose (sc:=ArithmeticModelCarrier.original_fact G (e 3) (basis (e 0)) (e 4) B Scope _
   (transitive _ _ _ _ (old_raw _ _ h) (ArithmeticTermTowerBounds.increasing 153 _ _))
   (syntax _ _ h) basis_model (scoped_operand _ _ h)).
 eapply (Allocation.open_tables G z (e 12) _ fees (at_cut _ _ h) sc).
 intros J f R T U Q D mv machine fixed state;rewrite answer_ren.
 pose (e':=acted f e). pose (v:=move G J f e mv h).
 unfold answer,base,RoundLogic.mapped;rewrite <-(ArithmeticTermTowerBounds.iterate_rename 1536 (e 0) f),
   <-(ArithmeticTermTowerBounds.iterate_rename 768 (e 0) f).
 exact (Converted.equation J machine (e' 7) (e' 8) (e' 9) (e' 10) (e' 11) (e' 12) Zero (e' 14)
   (e' 13) (e' 15) (e' 16) (e' 17) (e' 18) (e' 19) (e' 20) (e' 21) (e' 22) (e' 23)
   fixed state (given _ _ v) (donor_raw _ _ v) (donor_six _ _ v) (operand _ _ v)
   (left_source _ _ v) (right_source _ _ v) (left_cut _ _ v) (right_cut _ _ v) (left_code _ _ v) (right_code _ _ v)).
Qed.
Theorem equation G e (h:site G e):derives G (answer e).
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (basis (e 0)) (Succ (basis (e 0))))|].
 match goal with |-derives (?F::?I) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_binder G F);
    pose proof (and_right _ _ _ (here I F)) as basis_model end.
 unfold shift_term,basis in basis_model;rewrite ArithmeticTermTowerBounds.iterate_rename in basis_model.
 unfold shift_formula;rewrite answer_ren;eapply with_basis;[exact (move _ _ _ _ mv h)|exact basis_model].
Qed.
(** The receiver's raw and six widths are fixed. The rewritten child has
    credit against the physical old child. Every other paid field is
    listed in the data premise. No signed price or equation is supplied. *)
Theorem write G e LV LH D E s h g p q (h0:site G e)
 (marks:derives G (CertificateLabels.model LV LH)) (mark_space:derives G (Le (it 1536 (e 0)) LV))
 (old:derives G (Le (Conversion.cert (e 15) (e 16) p (e 23)) (it 1280 (e 0))))
 (data:Conversion.data G (Install.credit (base (e 0))) [e 11;D;E;e 17;e 18;s;h;g;e 21;e 22])
 (cost:derives G (Storage.paid (Add (Install.credit (base (e 0))) p) q))
 (child:derives G (CertificateLabels.paired LV LH (it 1536 (e 0)) (e 6) (e 11) D E q s h (e 17) g)):
 derives G (Install.result LV LH (it 1536 (e 0)) (e 6) (e 11) D E s h (e 18) g
 (Add (Install.credit (base (e 0))) (Conversion.cert (e 15) (e 16) p (e 23)))).
Proof.
 eapply Install.write;[exact (joint _ _ h0)|exact marks| | | |exact old|exact data|exact cost|exact child|
   exact (left_code _ _ h0)|exact (right_code _ _ h0)|exact (equation G e h0)].
 - rewrite <-ArithmeticTermTowerBounds.iterate_add;apply reflexive.
 - rewrite <-ArithmeticTermTowerBounds.iterate_add;exact mark_space.
 - pose proof (ArithmeticTermTowerBounds.expression_bound (Install.credit (Var 0)) G (fun _=>base (e 0))
    (base (e 0)) (fun _=>reflexive _ _)) as bound.
   unfold Install.credit in bound;cbn [subst_term] in bound;rewrite ?ArithmeticCallSyntax.numeral_subst in bound.
   change (derives G (Le (Install.credit (base (e 0))) (it (512+768) (e 0))));rewrite ArithmeticTermTowerBounds.iterate_add.
   eapply transitive;[exact bound|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Print Assumptions equation.
Print Assumptions write.
