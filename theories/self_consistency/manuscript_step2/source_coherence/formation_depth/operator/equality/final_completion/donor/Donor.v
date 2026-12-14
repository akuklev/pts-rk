(** The changed-binder operand is the written variable zero even when its
    original typing ends in conversion. All tag rows below are at the
    caller's proof key and source width. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptChangedDomain Require Newest.
From ManuscriptMeasuredRebase Require Converted.
From ManuscriptSourceSix Require VariableSelection TaggerFunction.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From PTSrk.SelfConsistency Require Import ArithmeticNumericConstructors
 ArithmeticStructuralCallBounds ArithmeticNumeralDeductions ArithmeticDiscreteOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Theorem from_typing G W R tags cu d D T
 (raw : derives G (model W R (Succ W)))
 (tagger : derives G (SubjectTags.model (Storage.ceiling W) tags))
 (typing : derives G (fact R (Succ W) Tree [cu; tj d D Newest.fresh T])) :
 derives G (TagPackets.ready_formula W tags cu Newest.fresh Newest.fresh).
Proof.
 exact (VariableSelection.from_tree G W R tags cu d D (nc 0) T raw tagger typing).
Qed.

(** The address of the zero numeral row fits wherever a two-field Tree
    row fits: the Natural opcode is smaller and both its fields are zero. *)
Lemma zero_from_tree G W R cu j
 (raw : derives G (model W R (Succ W)))
 (tree : derives G (fact R (Succ W) Tree [cu; j])) :
 derives G (fact R (Succ W) Natural [nc 0; Zero]).
Proof.
 apply ArithmeticNumericConstructors.zero; [exact raw |].
 eapply transitive; [|exact (ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ tree))].
 apply ArithmeticStructuralCallBounds.pair_monotone.
 - exact (ArithmeticNumeralDeductions.order 10 1 ltac:(lia) G).
 - apply ArithmeticStructuralCallBounds.pair_monotone; [apply zero |].
   apply ArithmeticStructuralCallBounds.pair_monotone; [apply zero |apply reflexive].
Qed.

(** Direct second-source interface for the changed-binder cut. *)
Theorem at_second_source G (e a : env) cu
 (raw : derives G (model (e 5) (e 6) (Succ (e 5))))
 (tagger : derives G (SubjectTags.model (Storage.ceiling (e 5)) (e 22)))
 (typing : derives G (fact (e 6) (Succ (e 5)) Tree [cu; Converted.operand a])) :
 derives G (TagPackets.ready_formula (e 5) (e 22) cu Newest.fresh Newest.fresh).
Proof. exact (from_typing _ _ _ _ _ _ _ _ raw tagger typing). Qed.

Theorem identify G W R tags cu d D T full marks
 (raw : derives G (model W R (Succ W)))
 (tagger : derives G (SubjectTags.model (Storage.ceiling W) tags))
 (typing : derives G (fact R (Succ W) Tree [cu; tj d D Newest.fresh T]))
 (selected : derives G (SubjectTags.row (Storage.ceiling W) tags cu full marks)) :
 derives G (And (Eq full Newest.fresh)
                (And (Eq marks Newest.fresh) (fact R (Succ W) Natural [nc 0; Zero]))).
Proof.
 pose (canonical := from_typing _ _ _ _ _ _ _ _ raw tagger typing).
 pose (same := TaggerFunction.unique _ _ _ _ _ _ _ _ tagger selected (and_left _ _ _ canonical)).
 exact (and_intro _ _ _ (and_left _ _ _ same)
          (and_intro _ _ _ (and_right _ _ _ same) (zero_from_tree _ _ _ _ _ raw typing))).
Qed.

Corollary from_formation G W R tags cu d D rank full marks grade
 (raw : derives G (model W R (Succ W)))
 (tagger : derives G (SubjectTags.model (Storage.ceiling W) tags))
 (formed : derives G (Faithful.formed W R tags d D Newest.fresh rank cu full marks grade)) :
 derives G (And (Eq full Newest.fresh)
                (And (Eq marks Newest.fresh) (fact R (Succ W) Natural [nc 0; Zero]))).
Proof.
 eapply identify; [exact raw |exact tagger |exact (and_left _ _ _ formed) |].
 exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ formed))).
Qed.

Print Assumptions from_typing.
Print Assumptions zero_from_tree.
Print Assumptions at_second_source.
Print Assumptions identify.
Print Assumptions from_formation.
