(** Identify the output of the fixed substitution machine against an
    independently selected erasure of the full substituted classifier. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax ArithmeticFactTransport.
From ManuscriptPassCompactErasure Require ErasedCut.
From ManuscriptPassSignedWalk Require Import Frame OffsetOperand.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require RawWrites AnswerViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R (Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R (Succ W) H).

Theorem row G e V H C T X L W R n k d u t x a b c
 (fixed:derives G (services e)) (state:derives G (live e n k d u)) (term_scope:derives G (source (params e) n t))
 (base:derives G (raw C T)) (old:derives G (six V H C T))
 (dest:derives G (raw W R)) (new:derives G (six X L W R))
 (operand:derives G (erases V H n a u)) (body:derives G (erases V H (Succ n) b t))
 (physical:derives G (RawWrites.sub C T k a b c)) (target:derives G (erases X L n c x)):
 derives G (output (params e) k u t x).
Proof.
 pose (machine:=and_left _ _ _ fixed).
 eapply (OffsetOperand.at_offset G (params e) n k d u t _ machine (and_left _ _ _ state) (and_right _ _ _ state) term_scope).
 intros J f z mv limit candidate;rewrite output_rename.
 pose proof (mv _ base) as a0;pose proof (mv _ dest) as a1;rewrite model_rename in a0,a1.
 pose proof (mv _ old) as h0;pose proof (mv _ new) as h1;rewrite model_ren in h0,h1.
 pose proof (mv _ operand) as op;pose proof (mv _ body) as bd;pose proof (mv _ target) as out;rewrite erases_ren in op,bd,out.
 pose proof (mv _ physical) as full;rewrite AnswerViews.sub_ren in full.
 pose proof (mv _ machine) as bank;rewrite conditions_rename in bank.
 pose (eq:=ErasedCut.agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 h0 a1 h1 (target_model _ _ bank)
   (mv _ (and_left _ _ _ state)) op bd full out candidate).
 eapply ArithmeticFactTransport.transport;[|exact candidate].
 exact (eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq,tt)))).
Qed.
Print Assumptions row.
