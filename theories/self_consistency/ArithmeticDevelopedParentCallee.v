(** Recover the next lambda's two formation grades from the actual
    lower result. Its argument grade is strictly smaller than the
    classifier grade recorded at the preceding call. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticCapturedBetaEndpoint ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticFusedCompactVariableOrigin
 ArithmeticSourceBinderOffsets ArithmeticSourceLambdaGrades ArithmeticLambdaClassifierComponents ArithmeticTypedSourceProductTyping ArithmeticMaximumFunctionality
 ArithmeticFusedRetainedCalleeFormation ArithmeticRankedLookupInterfaces ArithmeticFusedMarkedCalleeHistory ArithmeticWorkerBodyLabelledLambda
 ArithmeticDevelopedPhysicalNeutralLower ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticLiftedPassConstructors ArithmeticStampCopyProgram
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedParentCallee.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation input:=ArithmeticSourceBinderOffsets.input. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation body:=ArithmeticFusedRetainedCalleeFormation.body_fields.
Local Abbreviation obs:=ArithmeticLiftedPassCases.observations. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.

Lemma endpoint G M s t x h u k (r:derives G(row M s t x h u k))(typed0:derives G(ty M(s 0)(s 1)(s 5)(s 6))):
 derives G(input M(s 0)(s 1)(s 5)(s 6)(s 9)(s 10)).
Proof. apply and_intro;[apply and_intro;[exact typed0|field r]|apply and_intro;field r]. Qed.

Definition formed G M n D T cv A t Z:=forall J f C a i b j,mv G J f->derives J(Eq(rn f T)(pi(rn f A)C))->
 derives J(And(Le(Succ i)(rn f cv))(Le j(rn f cv)))->derives J(body(rename_parameters f M)(rn f n)(rn f D)(rn f A)(rn f t)C a i b j)->
 derives J(rename_formula f Z).

Theorem declaration G M n D y T c cv A t Z (cfg:derives G(conditions M))(packet:derives G(input M n D y T c cv))
 (shape:derives G(Eq y(lam A t)))(go:formed G M n D T cv A t Z):derives G Z.
Proof.
 pose(subject:=and_left _ _ _ packet). pose(classifier:=and_left _ _ _ (and_right _ _ _ packet)).
 assert(lt:derives G(ty M n D(lam A t)T))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ subject)];repeat first[split|exact tt|apply eq_reflexivity|exact shape]).
 assert(ln:derives G(nf M n(lam A t)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ subject)];repeat first[split|exact tt|apply eq_reflexivity|exact shape]).
 eapply(ArithmeticLambdaClassifierComponents.choose G M n D A t T Z cfg ln lt).
 intros J f C more typed_eq. pose(P:=rename_parameters f M).
 assert(tf:derives J(ty P(rn f n)(rn f D)(lam(rn f A)(rn f t))(rn f T)))by(pose proof(more _ lt)as z;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z).
 assert(norm:derives J(nf P(rn f n)(lam(rn f A)(rn f t))))by(pose proof(more _ ln)as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z).
 pose proof(more _ classifier)as cls;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren in cls.
 eapply(ArithmeticLambdaClassifierComponents.at_product J P(rn f n)(rn f D)(rn f A)(rn f t)(rn f T)C(rn f c)(rn f cv)_ ltac:(lift more cfg conditions_rename)norm tf).
 - exact(and_right _ _ _ cls).
 - rewrite ArithmeticArgumentPruning.unary_rename in cls;exact(and_left _ _ _ cls).
 - lift more (and_right _ _ _ (and_right _ _ _ packet)) fact_rename.
 - exact typed_eq.
 - intros K g a i b j ext components;pose(fg:=fun z=>g(f z));pose(both:=join _ _ _ _ _ more ext).
   rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in components.
   unfold P in components;rewrite ArithmeticCapturedBetaEndpoint.model_comp in components.
   pose(cc:=and_left _ _ _ components).
   pose(view:=ArithmeticMaximumFunctionality.maximum_view K _ _ _ (Succ i)j(rn fg cv)(original_model K(rename_parameters fg M)ltac:(lift both cfg conditions_rename))
     (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cc)))).
   eapply(go K fg(rn g C)a i b j both).
   + pose proof(ext _ typed_eq)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in eq0;exact eq0.
   + apply and_intro;[exact(and_left _ _ _ view)|exact(and_left _ _ _ (and_right _ _ _ view))].
   + apply and_intro;[apply and_intro;apply and_intro;field cc|exact(and_right _ _ _ components)].
Qed.

Theorem signed G M s t x h u k A b Z (mc:derives G(conditions M))(r:derives G(row M s t x h u k))(typed0:derives G(ty M(s 0)(s 1)(s 5)(s 6)))
 (shape:derives G(Eq(s 5)(lam A b)))(go:ArithmeticSourceLambdaGrades.evidence G M(s 0)(s 1)(s 6)(s 9)(s 10)A b Z):derives G Z.
Proof. exact(ArithmeticSourceLambdaGrades.supply G M(s 0)(s 1)(s 5)(s 6)(s 9)(s 10)A b Z mc(endpoint G M s t x h u k r typed0)shape go). Qed.

(** The physical beta supplies both the sibling and the substitution from
    this frame. The next lower row types its own result and can be used as
    the premise of another enclosing application. *)
Theorem at_beta G M Q s t x h u k q v Z (mc:derives G(conditions M))(mq:derives G(conditions Q))
 (r:derives G(row M s t x h u k))(typed0:derives G(ty M(s 0)(s 1)(s 5)(s 6)))(shape:derives G(Eq(s 5)(lam(v 7)(v 11))))
 (arg:derives G(typed Q(s 0)(s 1)(v 8)(v 7)))(neutral:derives G(Not(ArithmeticTypedEnvironmentSyntax.lambda(v 8))))
 (raw:derives G(model(q 3)(q 2)(Succ(q 3))))(actual:derives G(obs q beta v))
 (go:forall J f C a i b j,mv G J f->derives J(Eq(rn f(s 6))(pi(rn f(v 7))C))->derives J(And(Le(Succ i)(rn f(s 10)))(Le j(rn f(s 10))))->
   forall K g H T lu lh cu ch,mv J K g->derives K(conditions H)->
   derives K(row H(slots(rn g(rn f(s 0)))(rn g(rn f(s 1)))(rn g(rn f(v 8)))(rn g(rn f(v 7)))(rn g C)(rn g(rn f(v 12)))T(rn g a)(rn g i)(rn g b)(rn g j))(rn g(rn f(v 11)))lu lh cu ch)->
   derives K(input H(rn g(rn f(s 0)))(rn g(rn f(s 1)))(rn g(rn f(v 12)))T(rn g b)(rn g j))->derives K(rename_formula g(rename_formula f Z))):derives G Z.
Proof.
 eapply(declaration G M(s 0)(s 1)(s 5)(s 6)(s 9)(s 10)(v 7)(v 11)Z mc(endpoint G M s t x h u k r typed0)shape).
 intros J f C a i b j more eq0 grade formed.
 eapply(ArithmeticDevelopedPhysicalNeutralLower.at_contractum J(rename_parameters f M)(rename_parameters f Q)(rn f(s 0))(rn f(s 1))(rn f(v 8))(rn f(v 7))(rn f(v 11))C
 a i b j(rn f(v 12))(rn f(q 3))(rn f(q 2))_ ltac:(lift more mc conditions_rename)ltac:(lift more mq conditions_rename)formed ltac:(lift more arg ArithmeticFusedCompactVariableOrigin.typed_ren)).
 - pose proof(more _ neutral)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no;exact no.
 - lift more raw model_rename.
 - pose proof(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ actual)))as op.
   change(derives G(fact(q 2)(Succ(q 3))Substitute[Zero;v 8;v 11;v 12]))in op;lift more op fact_rename.
 - intros K g H T lu lh cu ch next cfg nextrow finish.
   eapply(go J f C a i b j more eq0 grade K g H T lu lh cu ch next cfg nextrow);exact(endpoint _ _ _ _ _ _ _ _ nextrow finish).
Qed.
End ArithmeticDevelopedParentCallee.
Print Assumptions ArithmeticDevelopedParentCallee.declaration.
Print Assumptions ArithmeticDevelopedParentCallee.signed.
Print Assumptions ArithmeticDevelopedParentCallee.at_beta.
