(** A signed normal term of positive grade has either a lambda or a
    variable at the head of its function spine, whatever its classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineGenerated ArithmeticFusedOccurrenceCopySpineNeutralSource ArithmeticFusedOccurrenceCopySpineSource
 ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedPositiveOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation md:=ArithmeticRankedRedexCases.model_at. Local Abbreviation mark:=ArithmeticRankedRedexCases.entry. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation tab:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row.
Theorem heads G X Z n D t T l g h i B (M:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(S:derives G(tab X Z))(R:derives G(row X Z n D t T l))
 (old:derives G(md(src X)))(ranked:derives G(mark(src X)Zero n t l g h))(pos:derives G(Le(Succ i)g))(fit:derives G(Le t B)):
 derives G(Or(shape true t)(inert B t)).
Proof.
 eapply(ArithmeticRankedRedexCases.invert G(src X)Zero n t l g h _ old ranked);intros K f mv k s b ed en et el eg eh checks kids.
 cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren,ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
 destruct k as [[]|[]|redex].
 - apply or_right;eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[exact et|].
   apply ArithmeticFusedOccurrenceCopySpineClosed.variable;eapply left_equality;[apply symmetry;exact et|exact(mv _ fit)].
 - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|eapply forward;[apply arithmetic,order_zero|]].
   eapply right_equality;[apply symmetry;exact eg|exact(mv _ pos)].
 - apply or_left;eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact et.
 - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|eapply forward;[apply arithmetic,order_zero|]].
   eapply right_equality;[apply symmetry;exact eg|exact(mv _ pos)].
 - pose(Y:=rx f X). pose proof(mv _ R)as r0;rewrite ArithmeticFusedSelectedTypedMark.row_ren in r0.
   pose(app0:=binary TApp(s 2)(s 3)). assert(typed:derives K(row Y(rn f Z)(rn f n)(rn f D)app0(rn f T)(rn f l)))by(eapply ArithmeticFactTransport.transport;[|exact r0];repeat first[split|apply eq_reflexivity|apply symmetry;exact et|exact tt]).
   assert(sm:derives K(Le app0(rn f B)))by(eapply left_equality;[apply symmetry;exact et|exact(mv _ fit)]).
   apply or_right;eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[exact et|].
   eapply(ArithmeticFusedOccurrenceCopySpineNeutralSource.from_declaration K Y(rn f n)(rn f D)(rn f B)app0);[exact sm|].
   eapply ArithmeticFusedOccurrenceCopySpineSource.application_checked;[lift mv M ArithmeticHereditaryNormalSetup.conditions_rename|lift mv S ArithmeticFusedSelectedTypedMarkTable.model_ren|exact sm|exact typed].
Qed.
End ArithmeticDevelopedPositiveOperand.
Print Assumptions ArithmeticDevelopedPositiveOperand.heads.
