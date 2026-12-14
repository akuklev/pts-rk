(** Select the whole substituted product erasure, then project both real
    component erasures from it. The codomain remains at successor depth. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticSourceStageSelection ArithmeticTermTowerBounds
 ArithmeticEquality ArithmeticOperationLeaves.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptPaidConversion Require Choice.
From ManuscriptErasureSubstitute Require RawWrites AnswerViews FullNodes ProductPayload.
From AgreementIntegration Require AgreementProductView.
From ManuscriptDeletedFormation Require Formation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation env:=RoundLogic.env.
Local Abbreviation act f e:=(RoundLogic.mapped(rn f)e).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation sub:=RawWrites.sub.
Lemma formed G e X Y y (s:Formation.site G e)
 (shape:derives G(Eq(e 16)(prod(e 8)(e 9)X Y)))
 (hy:derives G(Eq(e 17)SubjectTags.zero_sort))(ht:derives G(Eq(e 18)(sort(e 15))))
 (selected:derives G(erases(it 1536(e 0))(e 2)(e 5)(e 16)y)):derives G(Formation.result e).
Proof.
 pose (whole:=transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _) shape selected).
 eapply(AgreementProductView.open_product G _ _ _ _ _ _ _ _ _ _ _ (Formation.six _ _ s) whole).
 intros J f v mv view;rewrite Formation.result_ren.
 pose(e':=act f e).
 pose proof(mv _ shape)as sx;cbn[rename_formula]in sx;rewrite ProductPayload.prod_ren in sx.
 pose proof(mv _ hy)as sy;cbn[rename_formula]in sy;rewrite Formation.zero_sort_ren in sy.
 pose proof(mv _ ht)as st;cbn[rename_formula]in st;unfold sort in st;rewrite ArithmeticArgumentPruning.unary_rename in st.
 pose proof(AgreementProductView.domain_row _ _ _ _ _ _ _ _ _ _ _ _ view)as left.
 pose proof(AgreementProductView.codomain_row _ _ _ _ _ _ _ _ _ _ _ _ view)as right.
 rewrite ArithmeticTermTowerBounds.iterate_rename in left,right.
 exact(Formation.resident J e' (rn f X)(rn f Y)(v 9)(v 10)(Formation.move G J f e mv s)sx sy st left right).
Qed.
Theorem write G e V H W R k u w l b (s:Formation.site G e)
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (cut:derives G(Le k(e 5)))(operand:derives G(erases V H(e 5)u w))
 (old:derives G(erases V H(Succ(e 5))(prod(e 8)(e 9)(e 10)(e 11))b))
 (full:derives G(sub W R k u(prod(e 8)(e 9)(e 10)(e 11))(e 16)))
 (labels:derives G(sub W R k l SubjectTags.zero_sort(e 17)))
 (classifier:derives G(sub W R k u(sort(e 15))(e 18))):derives G(Formation.result e).
Proof.
 pose(hy:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ raw labels).
 pose(ht:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ raw classifier).
 eapply(Choice.choose G (e 0)(e 1)(e 2)V H W R(e 5)k u w _ b(e 16)_ raw six cut operand old full
   (Formation.raw _ _ s)(Formation.six _ _ s)(ArithmeticCallBounds.forget_successor _ _ _(Formation.depth _ _ s))(Formation.size _ _ s)).
 intros J f y mv _ selected;rewrite Formation.result_ren.
 pose(e':=act f e). pose(sf:=Formation.move G J f e mv s).
 pose proof(mv _ hy)as sy;change(derives J(Eq(e' 17)(rn f SubjectTags.zero_sort)))in sy;rewrite Formation.zero_sort_ren in sy.
 pose proof(mv _ ht)as st;cbn[rename_formula]in st;rewrite ArithmeticArgumentPruning.unary_rename in st.
 pose proof(mv _ raw)as r;rewrite model_rename in r.
 pose proof(mv _ full)as op;rewrite AnswerViews.sub_ren,ProductPayload.prod_ren in op.
 eapply(FullNodes.product J _ _ _ _ _ _ _ _ _ _ r op);intros I g X Y raised mg shape _ _ _.
 rewrite Formation.result_ren.
 pose proof(mg _ selected)as found;rewrite erases_ren,ArithmeticTermTowerBounds.iterate_rename in found.
 pose proof(mg _ sy)as sy';cbn[rename_formula]in sy';rewrite Formation.zero_sort_ren in sy'.
 pose proof(mg _ st)as st';cbn[rename_formula]in st';rewrite ArithmeticArgumentPruning.unary_rename in st'.
 exact(formed I (act g e') X Y (rn g y) (Formation.move J I g e' mg sf) shape sy' st' found).
Qed.
Print Assumptions write.
