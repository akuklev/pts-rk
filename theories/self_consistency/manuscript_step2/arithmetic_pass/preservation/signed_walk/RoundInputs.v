(** The signed part of a six-rule conversion at a physical pass receiver.
    All substitution services are locally allocated. The full Code and
    substitution donor has an independent, unrestricted width. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticOriginalModelExistence
 ArithmeticSourceModelWitnesses ArithmeticModelCarrier.
From ManuscriptPassSignedWalk Require Import RoundFunds.
From ManuscriptPassSignedWalk Require Frame Allocation.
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
(** Incoming digit, earlier S/H and W/R, receiving raw/six tables,
    independent V/H and C/R, depth, cutoff, full/erased operand,
    the two old and new full classifiers, the two old and new erasures,
    and the original signed certificate number. *)
Record site G (e:env) : Type := Site {
 original: derives G (six (e 1) (e 2) (e 3) (e 4));
 syntax: derives G (raw (e 3) (e 4));
 destination: derives G (raw (it 1280 (e 0)) (e 5));
 joint: derives G (six (it 1536 (e 0)) (e 6) (it 1280 (e 0)) (e 5));
 old_six: derives G (Le (e 1) (e 0)); old_raw: derives G (Le (e 3) (e 0));
 at_cut: derives G (Le (e 12) (e 11));
 scoped_operand: derives G (fact (e 4) (Succ (e 3)) Scope [e 11;e 14]);
 given: derives G (fact (e 2) (Succ (e 1)) Tree [Succ (e 11);e 23;e 19;e 20]);
 donor_raw: derives G (raw (e 9) (e 10)); donor_six: derives G (six (e 7) (e 8) (e 9) (e 10));
 operand: derives G (erases (e 7) (e 8) (e 11) (e 13) (e 14));
 left_source: derives G (erases (e 7) (e 8) (Succ (e 11)) (e 15) (e 19));
 right_source: derives G (erases (e 7) (e 8) (Succ (e 11)) (e 16) (e 20));
 left_cut: derives G (RawWrites.sub (e 9) (e 10) (e 12) (e 13) (e 15) (e 17));
 right_cut: derives G (RawWrites.sub (e 9) (e 10) (e 12) (e 13) (e 16) (e 18));
 left_code: derives G (erases (it 1536 (e 0)) (e 6) (e 11) (e 17) (e 21));
 right_code: derives G (erases (it 1536 (e 0)) (e 6) (e 11) (e 18) (e 22))
}.
Definition answer (e:env):=PaidStep.ticket Tree (it 1536 (e 0)) (e 6) (base (e 0)) (e 23) (e 11) (e 21) (e 22).
Lemma answer_ren e f:rename_formula f (answer e)=answer (acted f e).
Proof. unfold answer,base;rewrite PaidStep.ticket_ren,!ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition move G J f e (mv:moves G J f) (v:site G e):site J (acted f e).
Proof.
 destruct v as [old raw0 raw1 six1 s w cut scope row rawd sixd op ls rs lc rc lx ry].
 Ltac carry_field mv h := let v:=fresh in pose proof (mv _ h) as v;
   rewrite ?model_rename,?model_ren,?erases_ren,?AnswerViews.sub_ren,?fact_rename in v;
   cbn [rename_formula map] in v;rewrite ?ArithmeticTermTowerBounds.iterate_rename in v;exact v.
 constructor;[carry_field mv old|carry_field mv raw0|carry_field mv raw1|carry_field mv six1|
   carry_field mv s|carry_field mv w|carry_field mv cut|carry_field mv scope|carry_field mv row|
   carry_field mv rawd|carry_field mv sixd|carry_field mv op|carry_field mv ls|carry_field mv rs|
   carry_field mv lc|carry_field mv rc|carry_field mv lx|carry_field mv ry]. Qed.
Definition setup (e:env) B:=regs (e 0) (e 1) (e 2) (e 3) (e 4) B (e 5) (e 6) (e 11) (e 14).
Print Assumptions move.
