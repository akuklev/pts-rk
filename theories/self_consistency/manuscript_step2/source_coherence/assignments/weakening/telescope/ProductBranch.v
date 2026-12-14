(** The physical product alternative of BinderStep.lift, after opening its
    incoming Shift with ShiftNodes.split.  The two subproofs, their full-tag
    shifts and the height price are supplied by the recursive weakening. *)
From Stdlib Require Import List.
From ManuscriptChosenClassifier Require BinderStep.
From ManuscriptAssignmentWeakening Require Constructor ShiftNodes SelectedProduct.
From ManuscriptComparisonNodes Require ClauseView.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptSourceSix Require TaggerFunction.
From ManuscriptSourceTyping Require FormationSites Faithful.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage TagPackets.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticTreeCodes
 ArithmeticCallArguments ArithmeticTreeDeductions ArithmeticTypedSourceApplicationRules
 ArithmeticModelCarrier ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation pc := SubjectTags.product_case.
Local Abbreviation sh := ShiftNodes.shift.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation U := TypingProgram.sort.

Definition target ds D (fields : nat -> term) i :=
 match i with 0 => ds | 1 => D | _ => fields i end.

Theorem product G (e : nat -> term) ds declaration erased grade base
 a b p q x y T T' rank old A labels g old_height h
 (dst := BinderStep.next e ds declaration erased grade)
 (b' := target ds (TypingProgram.extend (e 11) declaration) b)
 (a' := SelectedProduct.at_depth a b' (a 2))
 (c := Constructor.proof pc a p) (v := Constructor.proof pc a' q)
 (left := Constructor.registers pc a p x) (right := Constructor.registers pc a' q y)
 (js := ClauseView.subjudgments pc a')
 (source : derives G (BinderStep.chosen e T rank old A labels g old_height))
 (incoming : derives G (sh (e 0) (e 1) Zero T T'))
 (node : derives G (Eq c old))
 (judgment : derives G (Eq (ClauseView.judgment_of pc a) (tj (e 10) (e 11) T (U rank))))
 (shape : derives G (Eq T' (SelectedProduct.subject b')))
 (origin : derives G (FormationSites.premises (e 0) (e 1) ArithmeticCheckerRules.rule_product a))
 (raw : derives G (model (e 0) (e 1) (Succ (e 0))))
 (depth : derives G (Depth.model (e 4) (e 5)))
 (tags : derives G (SubjectTags.model (Storage.ceiling (e 0)) (e 2)))
 (shift_model : derives G (model (e 6) (e 7) (Succ (e 6))))
 (raw_room : derives G (Le (Workspace.price base) (e 0)))
 (depth_room : derives G (Le (Workspace.price base) (e 4)))
 (shift_room : derives G (Le (Workspace.price (Storage.ceiling (e 0))) (e 6)))
 (before : RuleStorage.previous G (e 0) (e 2) pc left)
 (after : RuleStorage.previous G (e 0) (e 2) pc right)
 (frame : derives G (SelectedProduct.frame (e 0) (e 1) (a 2) b'))
 (code_fit : derives G (Le v base)) (list_fit : derives G (Le (codes js) base))
 (height_fit : derives G (Le h base)) (height_budget : derives G (Le h (e 3)))
 (children : forall i w s, nth_error (Constructor.children pc q) i = Some w ->
    nth_error js i = Some s -> derives G (row (e 0) (e 1) Tree [w;s]))
 (smaller : forall i w, nth_error (Constructor.children pc q) i = Some w ->
    derives G (DepthView.below (e 4) (e 5) w h))
 (domain_tag : derives G (sh (e 6) (e 7) Zero (x 0) (y 0)))
 (family_tag : derives G (sh (e 6) (e 7) (Succ Zero) (x 2) (y 2))) :
 derives G (And (BinderStep.chosen dst T' (a 11) v (SelectedProduct.full a y)
                          (SubjectTags.marks pc right) g h)
                (sh (e 6) (e 7) Zero A (SelectedProduct.full a y))).
Proof.
 pose (formed := and_left _ _ _ source).
 pose (original := and_left _ _ _ formed).
 pose (info := and_right _ _ _ formed).
 pose (natural := and_left _ _ _ info).
 pose (tag := and_left _ _ _ (and_right _ _ _ info)).
 change (derives G (Eq (tj (a 0) (a 1) (SelectedProduct.subject a) (U (a 11)))
                         (tj (e 10) (e 11) T (U rank)))) in judgment.
 destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ judgment)
   as [_ [_ [subject sorts]]].
 pose (selected := two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ node) (symmetry _ _ _ judgment) original).
 pose (physical := ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _
   (eq_reflexivity _ _) (symmetry _ _ _ subject) shape incoming).
 pose (edges := ShiftNodes.named G PiNode (e 0) (e 1) Zero (a 4) (a 5) (b' 4) (b' 5) raw physical).
 pose (carry := transitive _ _ _ _ (RuleStorage.carrier G (e 0))
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G (Storage.ceiling (e 0))) shift_room)).
 pose (move := ArithmeticModelCarrier.original_fact G (e 0) (e 6) (e 1) (e 7) Shift).
 pose (built := SelectedProduct.choose G (e 0) (e 1) (e 2) (e 4) (e 5) base (e 6) (e 7)
   Zero a b' p q x y h raw depth tags shift_model raw_room depth_room shift_room (zero _ _)
   selected before after origin frame code_fit list_fit height_fit children smaller
   (move _ carry raw shift_model (and_left _ _ _ edges))
   (move _ carry raw shift_model (and_right _ _ _ edges)) domain_tag family_tag).
 pose (tree := and_left _ _ _ built). pose (tail := and_right _ _ _ built).
 pose (measured := and_left _ _ _ tail). pose (rows := and_right _ _ _ tail).
 pose (canonical := and_left _ _ _ rows). pose (rest := and_right _ _ _ rows).
 pose (written := and_left _ _ _ rest).
 pose (shifted := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rest))).
 pose (same_tag := ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _
   (symmetry _ _ _ node) (eq_reflexivity _ _) (eq_reflexivity _ _) tag).
 pose (aligned := TaggerFunction.unique _ _ _ _ _ _ _ _ tags canonical same_tag).
 apply and_intro.
 - apply and_intro.
   + apply and_intro.
     * eapply two_equal; [apply eq_reflexivity| |exact tree].
       apply ArithmeticTypedSourceApplicationRules.tj_equal; try apply eq_reflexivity.
       exact (symmetry _ _ _ shape).
     * apply and_intro.
       -- eapply two_equal; [|apply eq_reflexivity|exact natural].
          exact (symmetry _ _ _ (ArithmeticTreeDeductions.unary_injective _ _ _ _ sorts)).
       -- apply and_intro; [exact written|apply and_intro].
          ++ exact (RuleStorage.data_paid G (e 0) (e 2) pc right after).
          ++ exact (RuleStorage.mark_paid G (e 0) (e 2) pc right after).
   + exact (and_intro _ _ _ measured height_budget).
 - exact (ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _
    (eq_reflexivity _ _) (and_left _ _ _ aligned) (eq_reflexivity _ _) shifted).
Qed.

Print Assumptions product.
