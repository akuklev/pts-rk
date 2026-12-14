(** Form a callee row in the destination and pack it in the original
    lower-row envelope. All witness bounds come from the two physical reads. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticFusedExposedCalleeRow ArithmeticFusedCalleeProductRead
 ArithmeticFusedSortGradeInduction ArithmeticFusedRetainedPaidReturn ArithmeticFusedRetainedCalleeInputs ArithmeticFusedCompactVariableOrigin ArithmeticCapturedLowerEntry
 ArithmeticTypedEnvironmentSyntax ArithmeticRankedLookupInterfaces ArithmeticFusedCallerProductTyping ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticTypedSourcePackets ArithmeticParallelPassBounds ArithmeticFusedPathDeclarationSquarePrice ArithmeticSourceModelWitnesses.
Module ArithmeticFusedPaidCalleeFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation bound:=ArithmeticFusedCalleeProductRead.bounds. Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows.
Local Abbreviation cash:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation paid M v s t:=(ArithmeticFusedRetainedPaidReturn.priced_return M v(s 0)(s 1)(s 2)(s 3)t(s 4)(s 5)(s 6)(s 7)(s 8)(s 9)(s 10)).
Local Abbreviation raw M op a:=(fact(syntax_table M)(Succ(syntax_bound M))op a).
Local Opaque iterate.
Definition result M v (s:nat->term) t a b ca i cb k:=And(rows M v s t)
 (And(ty M(s 0)(s 1)(s 5)(s 6))(And(Eq(s 6)(pi a b))(And(grades M(s 0)(s 1)a b ca i cb k)(raw M Maximum[Succ i;k;s 10])))).
Lemma result_ren M v s t a b ca i cb k f:rename_formula f(result M v s t a b ca i cb k)=
 result(rename_parameters f M)(rn f v)(act f s)(rn f t)(rn f a)(rn f b)(rn f ca)(rn f i)(rn f cb)(rn f k).
Proof. unfold result;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.bounded_ren,ArithmeticTypedEnvironmentSyntax.typing_rename,
 ArithmeticBinaryConstructors.binary_rename,ArithmeticRankedLookupInterfaces.grades_ren,fact_rename;reflexivity. Qed.
Theorem at_product G M v s t a b ca i cb k rank
 (mm:derives G(conditions M))(room:derives G(cash v M))(small:bound G(iterate 1200 v)[s 0;s 1;s 5;pi a b;i;k])
 (operand:derives G(typed M(s 0)(s 1)(s 2)(s 3)))(r:derives G(paid M v s t))
 (proper:derives G(ty M(s 0)(s 1)(s 5)(pi a b)))(shape:derives G(Eq(s 6)(pi a b)))
 (formed:derives G(grades M(s 0)(s 1)a b ca i cb k))(ih:derives G(prior M rank))(lower:derives G(Le(Succ(s 8))rank)):
 derives G(result M v s t a b ca i cb k).
Proof.
 pose(w:=iterate 1200 v). pose(top:=increasing 1200 G v). pose(cap:=and_left _ _ _ r).
 assert(bounds:bound G w[s 0;s 1;s 2;s 3;s 5;s 6;s 10;i;k]).
 {intros [|[|[|[|[|[|[|[|[|j]]]]]]]]];first[exact(small 0)|exact(small 1)|exact(transitive _ _ _ _ (and_left _ _ _ cap)(height_monotone 652 1200 ltac:(lia)G v))|
 exact(transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ cap))top)|exact(small 2)|exact(left_equality _ _ _ _ (symmetry _ _ _ shape)(small 3))|
 exact(transitive _ _ _ _ (and_right _ _ _ (and_right _ _ _ cap))top)|exact(small 4)|exact(small 5)|destruct j;apply zero]. }
 eapply(ArithmeticFusedRetainedCalleeInputs.open_inputs _ _ _ _ _ _ mm operand r);intros J f x h y j m prices entry.
 rewrite result_ren. pose(M1:=rename_parameters f M). pose(s1:=act f s). pose(v1:=rn f v). pose(w1:=iterate 1200 v1).
 pose(mm1:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose proof(m _ shape)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 pose proof(m _ formed)as g;rewrite ArithmeticRankedLookupInterfaces.grades_ren in g.
 pose proof(m _ proper)as fn;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in fn.
 assert(lim:bound J w1[s1 0;s1 1;s1 2;s1 3;s1 5;s1 6;s1 10;rn f i;rn f k]).
 {intros idx;unfold w1,v1;rewrite <-iterate_rename.
  destruct idx as [|[|[|[|[|[|[|[|[|z]]]]]]]]];first[exact(m _ (bounds 0))|exact(m _ (bounds 1))|exact(m _ (bounds 2))|
  exact(m _ (bounds 3))|exact(m _ (bounds 4))|exact(m _ (bounds 5))|exact(m _ (bounds 6))|exact(m _ (bounds 7))|exact(m _ (bounds 8))|destruct z;apply zero]. }
 pose(out:=ArithmeticFusedExposedCalleeRow.at_product J M1 w1 s1(rn f t)x h y j(rn f a)(rn f b)(rn f ca)(rn f i)(rn f cb)(rn f k)(rn f rank)
 mm1(ArithmeticFusedExposedCalleeRow.at_window J M1 v1 ltac:(lift m room ArithmeticFusedPathDeclarationSquarePrice.radius_ren))lim entry eq0 g
 ltac:(lift m ih ArithmeticFusedSortGradeInduction.prior_ren)(m _ lower)).
 pose(cf:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ out))))).
 unfold result;apply and_intro;[exact(ArithmeticFusedRetainedCalleeInputs.pack J M1 v1 s1(rn f t)x h y j prices out)|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact fn];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact eq0].
 - apply and_intro;[exact eq0|apply and_intro;[exact g|]].
   eapply(ArithmeticFusedCallerProductTyping.maximum J M1 M1(s1 0)(s1 1)(rn f a)(rn f b)(rn f ca)(rn f i)(rn f cb)(rn f k)(s1 9)(s1 10)mm1 mm1).
   + eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ cf)];repeat first[split|exact tt|apply eq_reflexivity|exact eq0].
   + apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ cf)];repeat first[split|exact tt|apply eq_reflexivity|exact eq0]|field out].
   + exact g.
Qed.
End ArithmeticFusedPaidCalleeFormation.
Print Assumptions ArithmeticFusedPaidCalleeFormation.at_product.
