(** What a fixed receiver owes for a successful single lift, and the actual
    full Shift at an original sort at any depth of conversion. *)
From Stdlib Require Import List.
From ManuscriptChosenClassifier Require BinderStep.
From ManuscriptSingleWeakening Require SortOccurrence.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage.
From ManuscriptSourceSix Require TaggerFunction.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticSourceModelWitnesses ArithmeticOperationLeaves ArithmeticCallArguments ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Theorem receiver_fields G b dst (weak:BinderStep.lift G b dst) J f
 (move:ArithmeticSourceModelWitnesses.extends G J f) t t' a p A l g h
 (old:derives J(BinderStep.chosen(RoundLogic.mapped(rn f)b)t a p A l g h))
 (step:derives J(row(rn f(b 0))(rn f(b 1))Shift[Zero;t;t'])):
 derives J(And(Le(rn f(dst 10))(rn f(dst 0)))(Le(rn f(dst 11))(rn f(dst 0)))).
Proof.
 eapply(weak J f move _ _ _ _ _ _ _ _ _ old step).
 intros I k next a' p' A' l' h' got shifted.
 pose(fields:=fst(CutCodomain.label_fields _ _ _ _ _ _ _ _ (and_left _ _ _(and_left _ _ _ got)))).
 exact(and_intro _ _ _ (fst fields)(snd fields)).
Qed.

Theorem sort G b u t' a p A l g h
 (raw:derives G(model(b 0)(b 1)(Succ(b 0))))(tags:derives G(SubjectTags.model(Storage.ceiling(b 0))(b 2)))
 (dst:derives G(model(b 6)(b 7)(Succ(b 6))))(room:derives G(Le(b 0)(b 6)))
 (old:derives G(BinderStep.chosen b(U u)a p A l g h))(step:derives G(row(b 0)(b 1)Shift[Zero;U u;t'])):
 derives G(And(Eq t'(U u))(And(TaggerFunction.same A l(U u)SubjectTags.zero_sort)
 (row(b 6)(b 7)Shift[Zero;A;U u]))).
Proof.
 pose(F:=and_left _ _ _ old).
 pose(info:=SortOccurrence.from_tree _ _ _ _ _ _ _ _ _ raw tags(and_left _ _ _ F)).
 pose(aligned:=TaggerFunction.unique _ _ _ _ _ _ _ _ tags
 (and_left _ _ _(and_right _ _ _(and_right _ _ _ F)))(and_left _ _ _(and_left _ _ _ info))).
 pose(fixed:=ArithmeticOperationLeaves.shift_sort_value _ _ _ _ _ _ _ raw step).
 pose(copied:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ room raw dst step).
 exact(and_intro _ _ _ fixed(and_intro _ _ _ aligned(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _
 (eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _(and_left _ _ _ aligned))fixed copied))).
Qed.
Print Assumptions receiver_fields.
Print Assumptions sort.
