(** Compare two independently formed source sorts at their actual selected
    occurrences. The signed family is queried at those very two sites. *)
From ManuscriptSourceSix Require Export SelectedTags SelectionBounds.
From AgreementIntegration Require AgreementProductView AgreementProjectedRows AgreementUniverseIndices.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality.
From ManuscriptArithmeticTyping Require ErasureFunctionViews TypingViews.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation U:=(unary TSort).
Definition frame p e:=SignedRows.regs[e 0;e 1;e 2;p 0;p 1;p 3;Succ(p 2);e 7;e 8;e 9].
Lemma code_at_sort G e k a (raw:derives G(SignedOriginal.original e))(tags:derives G(SubjectTags.model(Storage.ceiling(e 0))(e 2)))
 (site:derives G(selected e(U k)a)):derives G(SignedRows.er(e 3)(e 4)(e 7)(U k)(erased a)).
Proof.
 pose(canonical:=SelectedTags.sort _ _ _ _ raw tags site).
 exact(ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(and_left _ _ _ canonical)
 (SignedReflexivity.erasure _ _ _ _ site)).
Qed.
Theorem from_answer G p left_env right_env cap k l a b
 (F:=frame p left_env)(F':=frame p right_env)(models:AgreementProjectedRows.supply G p)
 (raw:derives G(SignedOriginal.original F))(tags:derives G(SubjectTags.model(Storage.ceiling(F 0))(F 2)))
 (raw':derives G(SignedOriginal.original F'))(tags':derives G(SubjectTags.model(Storage.ceiling(F' 0))(F' 2)))
 (depth:derives G(Eq(F' 7)(F 7)))
 (left:derives G(selected F(U k)a))(right:derives G(selected F'(U l)b))
 (edge:derives G(answer F cap(erased a)(erased b))):derives G(Eq k l).
Proof.
 pose(P:=code_at_sort _ _ _ _ raw tags left);pose(Q0:=code_at_sort _ _ _ _ raw' tags' right).
 pose(Q:=ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ depth(eq_reflexivity _ _) Q0).
 eapply SignedFamily.open_answer;[exact edge|]. intros J f mv q size tree.
 pose proof(mv _ P)as L;pose proof(mv _ Q)as R;unfold SignedRows.er,ErasureFunctionViews.erases in L,R;
 rewrite fact_rename in L,R;cbn[map]in L,R;rewrite ArithmeticArgumentPruning.unary_rename in L,R.
 exact(AgreementUniverseIndices.sort_indices J _ _ _ _ _ _ q (AgreementProjectedRows.move _ _ _ _ mv models)L R tree).
Qed.
Theorem from_family G p e B cap k l a b (F:=frame p e)(models:AgreementProjectedRows.supply G p)
 (raw:derives G(SignedOriginal.original F))(tags:derives G(SubjectTags.model(Storage.ceiling(F 0))(F 2)))
 (path:derives G(family F B cap(U k)(U l)))(bounds:fits G B a b)
 (left:derives G(selected F(U k)a))(right:derives G(selected F(U l)b)):derives G(Eq k l).
Proof.
 apply(from_answer G p e e cap k l a b models raw tags raw tags(eq_reflexivity _ _)left right).
 exact(SignedFamily.read _ _ _ _ _ _ _ _ path bounds left right).
Qed.
Theorem funded G p e cap k l a b (F:=frame p e)(models:AgreementProjectedRows.supply G p)
 (raw:derives G(SignedOriginal.original F))(tags:derives G(SubjectTags.model(Storage.ceiling(F 0))(F 2)))
 (path:derives G(SignedFamily.family F (SelectionBounds.width(F 0)(F 3))cap(U k)(U l)))
 (left:derives G(selected F(U k)a))(right:derives G(selected F(U l)b)):derives G(Eq k l).
Proof. exact(from_family _ _ _ _ _ _ _ _ _ models raw tags path(SelectionBounds.both _ _ _ _ _ _ left right) left right). Qed.
Theorem formations G Q R H d C X Y k l cf cg A B h j g g' (original:derives G(model Q R(Succ Q)))
 (codes:derives G(Eq k l))(left:derives G(PhysicalConversion.formed Q R H d C X k cf A h g))
 (right:derives G(PhysicalConversion.formed Q R H d C Y l cg B j g')):
 derives G(And(Eq g g')(PhysicalConversion.formed Q R H d C Y l cg B j g)).
Proof.
 pose(P:=and_left _ _ _ (and_right _ _ _ left));pose(Q0:=and_left _ _ _ (and_right _ _ _ right)).
 pose(Q1:=two_equal _ _ _ _ _ _ _ _ codes(eq_reflexivity _ _)P).
 pose(E:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ original Q1 Q0).
 exact(and_intro _ _ _ E(and_intro _ _ _ (and_left _ _ _ right)
 (and_intro _ _ _ Q1(and_right _ _ _ (and_right _ _ _ right))))).
Qed.
Print Assumptions code_at_sort.
Print Assumptions from_answer.
Print Assumptions formations.
Print Assumptions funded.
Print Assumptions from_family.
