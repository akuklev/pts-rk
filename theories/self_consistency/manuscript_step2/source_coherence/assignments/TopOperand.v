(** The selected-variable beta instance accepts any actual original operand
    and its independently supplied full decoration. The operand's own proof
    types the contractum in this instance. *)
From Stdlib Require Import List.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptSourceAssignments Require TaggedLeaves LookupCut.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticSubstitutionConstructors
 ArithmeticSubstitutionVariableValues ArithmeticCallArguments ArithmeticTypedSourceApplicationRules ArithmeticEquality ArithmeticLogicalDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row Q O op xs := (fact O (Succ Q) op xs).
Local Abbreviation var := (unary TVar).
Local Abbreviation ext := (binary GExtend).

Theorem selected G Q O H W R d d' D A a h u c tag marks p term_out class_out
 (src : derives G (model Q O (Succ Q))) (dst : derives G (model W R (Succ W)))
 (tagger : derives G (SubjectTags.model (Storage.ceiling Q) H))
 (body : derives G (row Q O Tree [TaggedLeaves.proof d (ext D A) a h p;tj d (ext D A) (var a) h]))
 (arg : derives G (row Q O Tree [c;tj d' D u A]))
 (arg_tag : derives G (SubjectTags.row (Storage.ceiling Q) H c tag marks))
 (lk : derives G (row Q O Lookup [ext D A;Zero;h])) (index : derives G (row W R Natural [a;Zero]))
 (syntax : derives G (row W R Substitute [Zero;u;var a;term_out]))
 (classifier : derives G (row W R Substitute [Zero;u;h;class_out]))
 (tag_code : derives G (row W R Code [tag])) (room : derives G (Le (invoke Substitute [Zero;tag;var a;tag]) W)) :
 derives G (And (TaggedLeaves.tags Q H d (ext D A) a h p)
  (And (row Q O Tree [c;tj d' D term_out A])
  (And (SubjectTags.row (Storage.ceiling Q) H c tag marks)
  (And (row W R Substitute [Zero;tag;var a;tag]) (Eq class_out A))))).
Proof.
 apply and_intro; [exact (TaggedLeaves.physical _ _ _ _ _ _ _ _ _ tagger body)|].
 pose (same := ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ dst index syntax).
 apply and_intro.
 - eapply ArithmeticCheckerFacts.two_equal; [apply eq_reflexivity| |exact arg].
   eapply ArithmeticTypedSourceApplicationRules.tj_equal; try apply eq_reflexivity.
   exact (symmetry _ _ _ same).
 - apply and_intro; [exact arg_tag|apply and_intro].
   + exact (ArithmeticSubstitutionConstructors.selected _ _ _ _ _ _ dst tag_code index room).
   + exact (LookupCut.newest _ _ _ _ _ _ _ _ _ _ src dst lk classifier).
Qed.
Print Assumptions selected.
