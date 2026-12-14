(** A principal newest-variable codomain at a sort cuts to the exact
    operand proof. Its classifier is forced by the original lookup, and
    both tagger outputs live on the reused physical proof. *)
From Stdlib Require Import List.
From ManuscriptFormationHeight Require Depth Original.
From ManuscriptArithmeticDecoration Require TagInduction TagPackets SubjectTags Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticConstructorInversion ArithmeticCheckerInversion
 ArithmeticHornCases ArithmeticClauseArguments ArithmeticSubstitutionVariableValues ArithmeticSelectedVariableClassifier
 ArithmeticTypedSourceApplicationRules ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation U:=(unary TSort).
Local Abbreviation var:=(unary TVar).
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Definition sort_output:ArithmeticArgumentPruning.plan Shift 2 TSort (ArithmeticCheckerInversion.selected Shift)[shift_sort].
Proof. unfold ArithmeticCheckerInversion.selected;ArithmeticConstructorInversion.build_plan. Defined.
Theorem inverse_sort G W R k A b(raw:derives G(model W R(Succ W)))(edge:derives G(rr W R Shift[k;A;U b])):
 derives G(Eq A(U b)).
Proof.
 pose(sel:=ArithmeticArgumentPruning.checker G Shift 2 TSort _ sort_output W R(Succ W)[k;A;U b] b eq_refl raw edge).
 eapply ArithmeticHornCases.run;[|exact sel];split;[|exact tt].
 exact(ArithmeticClauseArguments.copy_branch shift_sort G W R(Succ W) Shift [Var 0;U(Var 1);U(Var 1)]
   [k;A;U b] 1 2 eq_refl eq_refl).
Qed.
Theorem from_operand G W R Q S V H K d D A b x u y p
 (old:derives G(model W R(Succ W)))(target:derives G(model Q S(Succ Q)))
 (dim:derives G(Depth.model V H))(tagger:derives G(SubjectTags.model(Storage.ceiling Q)K))
 (wq:derives G(Le W Q))(room:derives G(Le(Workspace.price W)V))
 (arg:derives G(rr W R Tree[p;tj d D u A]))(index:derives G(rr W R Natural[x;Zero]))
 (operation:derives G(rr W R Substitute[Zero;u;var x;y]))
 (lookup:derives G(rr Q S Lookup[binary GExtend D A;Zero;U b])):
 derives G(And(rr Q S Tree[p;tj d D y(U b)])
       (And(Depth.tree V H p p)(TagPackets.packet Q K p))).
Proof.
 pose(exact_subject:=ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ old index operation).
 pose(exact_class:=inverse_sort _ _ _ _ _ _ target (ArithmeticSelectedVariableClassifier.zero_shift _ _ _ _ _ _ target lookup)).
 pose(tree:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wq old target arg).
 apply and_intro.
 - eapply two_equal;[apply eq_reflexivity| |exact tree];apply ArithmeticTypedSourceApplicationRules.tj_equal;
   [apply eq_reflexivity|apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ exact_subject)|exact exact_class].
 - apply and_intro;[exact(Original.from_tree _ _ _ _ _ _ _ old dim room arg)|exact(TagInduction.typing _ _ _ _ _ _ _ _ _ target tagger tree)].
Qed.
Print Assumptions inverse_sort.
Print Assumptions from_operand.
