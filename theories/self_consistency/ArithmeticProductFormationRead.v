From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticRankedLookupInterfaces ArithmeticGreedyClassifierGrades ArithmeticRankStampVariableGrade ArithmeticSourceModelWitnesses ArithmeticTypedSourceTransfer ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTypingInversion ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport
 EAProofTactics ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticFusedZeroHead ArithmeticLambdaClassifierComponents ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourcePackets ArithmeticNormalReadIdentity ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticProductFormationRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticNormalizedProgram.ArithmeticNormalizedProgram EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models. Local Abbreviation fp:=ArithmeticGreedyClassifierGrades.footprint.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Abbreviation rm := rename_parameters.
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation inc := ArithmeticTypedSourceTransfer.includes.

(** Inverting the original product rule returns its own two formation
    judgments. Only the equality of the domain read uses its normality. *)
Definition members_using G Q n D A B T X (model:derives G (models Q)) (form:derives G (ty Q n D (pi A B) T))
 (identity:forall J f h u, mv G J f -> derives J (read (rm f Q) (rn f n) (rn f A) h u) -> derives J (Eq (rn f A) u))
 (use:forall J f a i b j,mv G J f->derives J(ranks(rm f Q)(rn f n)(rn f D)(rn f A)(rn f B)a i b j)->derives J(rename_formula f X)):derives G X.
Proof.
 pose(mn:=and_right _ _ _ model).
 eapply ArithmeticRelativeHornCases.run;[|exact(ArithmeticTypingInversion.typing_invert G TPi _ _ _ _ _ n D _ T mn form)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise. pose(f:=fun i=>12+i). pose(P:=rename_parameters f Q).
 match goal with |-derives (?F::?K) _=>pose(J:=F::K);pose(m:=ArithmeticSourceModelWitnesses.under_block 12 G(normal_bound Q)F);pose(actual:=here K F)end.
 pose(xs:=[n;D;pi A B;T]). pose(args:=ArithmeticRelativeHornArguments.argument J typing_product (syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(slot Typing)[Var 0;Var 1;pi(Var 2)(Var 3);srt(Var 10)]xs).
 pose(en:=args 0 eq_refl actual). pose(ec:=args 1 eq_refl actual). pose proof(args 2 eq_refl actual)as subj.
 cbn[nth xs]in subj;unfold ArithmeticClauseFormula.up in subj;rewrite ArithmeticBinaryConstructors.binary_rename in subj.
 pose(dom:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ subj). pose(cod:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ subj).
 pose(rec:=ArithmeticRelativeHornArguments.recursive_premise J typing_product(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(query Typing xs)).
 pose(ext:=ArithmeticRelativeHornArguments.external_premise J typing_product(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(query Typing xs)).
 pose(ta:=rec 0(slot Typing)[Var 0;Var 1;Var 2;srt(Var 6)]ltac:(cbn;lia)eq_refl actual). pose(tb:=rec 2(slot Typing)[Succ(Var 0);xt(Var 1)(Var 4);Var 3;srt(Var 8)]ltac:(cbn;lia)eq_refl actual).
 pose(row:=rec 1(slot ReadN)[Var 0;Var 2;Var 5;Var 4]ltac:(cbn;lia)eq_refl actual).
 pose(na:=ext 0 Natural[Var 6;Var 7]ltac:(cbn;lia)eq_refl actual). pose(nb:=ext 1 Natural[Var 8;Var 9]ltac:(cbn;lia)eq_refl actual).
 assert(out:derives J(Eq(rn f A)(Var 4))).
 { eapply (identity J f (Var 5) (Var 4) m);eapply ArithmeticFactTransport.transport;[|exact row];eqs. }
 eapply(use J f(Var 6)(Var 7)(Var 8)(Var 9)m). apply and_intro;apply and_intro;[|exact na| |exact nb].
 - eapply ArithmeticFactTransport.transport;[|exact ta];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact tb];repeat first[split|exact tt|apply eq_reflexivity|assumption|apply successor;exact en|apply ArithmeticBinaryConstructors.binary_equal;[exact ec|apply symmetry;exact out]].
Qed.

(** Recover both grades in the original checker Q. The normalized lambda
    and its typing derivation may have been produced in a larger checker M. *)
Theorem at_lambda G Q M n D z T A body S goal (mq:derives G (conditions Q)) (mm:derives G (conditions M))
 (into:derives G (inc Q M)) (formed:derives G (ty Q n D T S)) (value:derives G (typed M n D z T))
 (literal:derives G (Eq z (binary TLam A body)))
 (use:forall J f B a i b j,mv G J f -> derives J (Eq (rn f T) (pi (rn f A) B)) ->
    derives J (ranks (rm f Q) (rn f n) (rn f D) (rn f A) B a i b j) -> derives J (rename_formula f goal)) :
 derives G goal.
Proof.
 assert (nf0:derives G (nf M n (binary TLam A body))) by (eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ value)];eqs).
 assert (ty0:derives G (ty M n D (binary TLam A body) T)) by (eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ value)];eqs).
 pose (ann:=ArithmeticFusedZeroHead.first G M ArithmeticBinaryConstructors.LamNode n A body mm nf0).
 eapply (ArithmeticLambdaClassifierComponents.choose G M n D A body T _ mm nf0 ty0);intros J f B more prod.
 pose proof(more _ formed) as source;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in source.
 assert (sh:derives J(ty (rm f Q) (rn f n) (rn f D) (pi (rn f A) B) (rn f S))) by (eapply ArithmeticFactTransport.transport;[|exact source];eqs).
 eapply (members_using J (rm f Q) (rn f n) (rn f D) (rn f A) B (rn f S) _
    (ArithmeticTypedSourceTransfer.joint _ _ ltac:(lift more mq conditions_rename)) sh).
 - intros L g h u later rd;pose (both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later).
   rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in rd.
   rewrite !ArithmeticEquality.rename_term_comp.
   pose (access:=ltac:(lift both into ArithmeticTypedSourceTransfer.includes_rename):
      derives L (inc (rm (fun k=>g(f k)) Q) (rm (fun k=>g(f k)) M))).
   eapply (ArithmeticNormalReadIdentity.readback_identity _ true _ _ _ _ _ _ h u
      (normal_model _ _ ltac:(lift both mm conditions_rename)) ltac:(lift both ann ArithmeticHereditaryNormalSyntax.normal_rename)).
   eapply ArithmeticTypedSourceTransfer.auxiliary;[exact access|exact rd].
 - intros L g a i b j later grades;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in grades.
   eapply (use L _ (rn g B) a i b j (ArithmeticSourceStageSelection.compose _ _ _ _ _ more later));[|exact grades].
   pose proof(later _ prod) as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticEquality.rename_term_comp in eq0;exact eq0.
Qed.
End ArithmeticProductFormationRead.
Print Assumptions ArithmeticProductFormationRead.members_using.
Print Assumptions ArithmeticProductFormationRead.at_lambda.
