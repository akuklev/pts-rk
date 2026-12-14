(** The product case of physical source tag comparison. The two child
    classifier equations have existential wires at their own depths. *)
From ManuscriptSourceSix Require Export SelectedGrades.
From AgreementIntegration Require AgreementUniverseIndices AgreementProjectedRows.
From ManuscriptArithmeticDecoration Require Import SubjectTags RuleStorage Storage.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallCongruence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation U:=(unary TSort). Local Abbreviation rn:=rename_term.
Definition wires V H n a b x y q:=And(SignedRows.er V H n(U a)x)
 (And(SignedRows.er V H n(U b)y)(SignedRows.row V H n q x y)).
Definition equation V H n a b:=ArithmeticBoundedQuantifierBlocks.exists_block 3 V
 (wires(up 3 V)(up 3 H)(up 3 n)(up 3 a)(up 3 b)(Var 0)(Var 1)(Var 2)).
Lemma small V H n a b:bounded(equation V H n a b).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold wires;apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma wires_sub V H n a b x y q f:subst_formula f(wires V H n a b x y q)=
 wires(subst_term f V)(subst_term f H)(subst_term f n)(subst_term f a)(subst_term f b)(subst_term f x)(subst_term f y)(subst_term f q).
Proof. unfold wires,SignedRows.er,SignedRows.row;cbn[subst_formula];rewrite !fact_subst;cbn[map];rewrite !ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma put G V H n a b x y q (L:derives G(SignedRows.er V H n(U a)x))(R:derives G(SignedRows.er V H n(U b)y))
 (path:derives G(SignedRows.row V H n q x y)):derives G(equation V H n a b).
Proof.
 pose(v:=SignedRows.regs[x;y;q]);eapply(ArithmeticWitnessAssignments.witnesses G 3 V _ v).
 - intros [|[|[|i]]] size;try lia;apply ArithmeticDiscreteOrder.reflects;
   first[exact(field_bound _ _ _ _ _ 2 path)|exact(field_bound _ _ _ _ _ 3 path)|exact(field_bound _ _ _ _ _ 1 path)].
 - rewrite wires_sub,!ArithmeticLocalAssignments.assign_up;exact(and_intro _ _ _ L(and_intro _ _ _ R path)).
Qed.
Lemma read G p n a b (room:AgreementProjectedRows.supply G p)(saved:derives G(equation(p 0)(p 1)n a b)):derives G(Eq a b).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact saved].
 pose(mv:=under_block 3 G(p 0)(wires(up 3(p 0))(up 3(p 1))(up 3 n)(up 3 a)(up 3 b)(Var 0)(Var 1)(Var 2))).
 match goal with |-derives (?F::?J)_=>pose(P:=here J F)end.
 eapply(AgreementUniverseIndices.sort_indices _ _ _ _ _ _ _ (Var 2)(AgreementProjectedRows.move _ _ _ _ mv room));
 [exact(and_left _ _ _ P)|exact(and_left _ _ _ (and_right _ _ _ P))|exact(and_right _ _ _ (and_right _ _ _ P))].
Qed.
Theorem at_nodes G p n W H W' H' a b x h y j (room:AgreementProjectedRows.supply G p)
 (M:derives G(SubjectTags.model(ceiling W)H))(N:derives G(SubjectTags.model(ceiling W')H'))
 (P:derives G(Le(node product_case a)W))(Q:derives G(Le(node product_case b)W'))
 (left:RuleStorage.previous G W H product_case a)(right:RuleStorage.previous G W' H' product_case b)
 (L:derives G(SubjectTags.row(ceiling W)H(node product_case a)x h))(R:derives G(SubjectTags.row(ceiling W')H'(node product_case b)y j))
 (domain_class:derives G(equation(p 0)(p 1)n(a 5)(b 5)))
 (family_class:derives G(equation(p 0)(p 1)(Succ n)(a 6)(b 6)))
 (domain_tags:derives G(Eq(a 9)(b 9)))(family_tags:derives G(Eq(a 11)(b 11))):
 derives G(TaggerFunction.same x h y j).
Proof.
 pose(A:=SelectedTags.physical _ _ _ _ _ _ _ M P left L).
 pose(B:=SelectedTags.physical _ _ _ _ _ _ _ N Q right R).
 pose(da:=read _ _ _ _ _ room domain_class);pose(db:=read _ _ _ _ _ room family_class).
 apply and_intro.
 - eapply transitivity;[exact(and_left _ _ _ A)|]. eapply transitivity;[|eapply symmetry;exact(and_left _ _ _ B)].
   apply ArithmeticBinaryConstructors.binary_equal;[|exact family_tags].
   apply ArithmeticBinaryConstructors.binary_equal;[|exact domain_tags].
   apply ArithmeticBinaryConstructors.binary_equal;apply ArithmeticCallCongruence.pair_equal;
    [apply eq_reflexivity|exact da|apply eq_reflexivity|exact db].
 - eapply transitivity;[exact(and_right _ _ _ A)|eapply symmetry;exact(and_right _ _ _ B)].
Qed.
Print Assumptions small.
Print Assumptions put.
Print Assumptions read.
Print Assumptions at_nodes.
