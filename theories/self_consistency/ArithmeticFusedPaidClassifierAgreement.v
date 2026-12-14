(** Compare the classifier already seen at a normal subject with the
    callee's independently paid classifier read. The callee deduction
    determines the subject's type from the two reads. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceTransfer ArithmeticTypingFunctionality ArithmeticFusedMarkedCallee ArithmeticFusedMarkedCalleeHistory ArithmeticFusedCompactVariableOrigin
 ArithmeticCapturedLiteralEntry ArithmeticRankedLookupInterfaces ArithmeticFusedZeroHead ArithmeticBinaryConstructors ArithmeticNeutralClassifierReadback
 ArithmeticNormalizedProgram ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses.
Module ArithmeticFusedPaidClassifierAgreement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation dec:=ArithmeticFusedMarkedCalleeHistory.declaration. Local Abbreviation inputs:=ArithmeticFusedMarkedCallee.inputs.
Local Abbreviation receipt P:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation script P:=(ArithmeticNeutralClassifierReadback.pair(syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation allowed x i:=(Imp(ArithmeticTypedEnvironmentSyntax.lambda x)(Le i(Succ Zero))).

Lemma from_scripts G M n D y A t B F Z T ca i cb j x h u k
 (s:=slots n D y A B F Z ca i cb j)(mm:derives G(conditions M))(pn:derives G(nf M n(pi A B)))
 (decl:derives G(dec M s t))(arg:derives G(typed M n D y A))(safe:derives G(allowed y i))
 (subject:derives G(script M n y t F x h))(classifier:derives G(script M n y B Z u k))
 (observed:derives G(ty M n D F T)):derives G(Eq Z T).
Proof.
 pose(kids:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A B mm pn).
 pose(ranks:=and_left _ _ _ decl).
 assert(prepared:derives G(inputs M s t x h u k)).
 { apply and_intro;[apply and_intro;[exact arg|apply and_intro;[apply and_intro;[field(and_left _ _ _ ranks)|field kids]|field(and_left _ _ _ ranks)]]|].
   apply and_intro;[field decl|apply and_intro;[apply and_intro;[field(and_right _ _ _ ranks)|field kids]|]].
   apply and_intro;[field(and_right _ _ _ ranks)|apply and_intro;assumption]. }
 eapply(ArithmeticFusedMarkedCallee.safe G M s t x h u k _ mm prepared safe).
 intros J f N m mn inc row fresh.
 pose(obs:=ArithmeticTypedSourceTransfer.auxiliary J (rename_parameters f M) N ArithmeticNormalizedProgram.Typing _
   inc ltac:(lift m observed ArithmeticTypedEnvironmentSyntax.typing_rename)).
 exact(ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ mn)(normal_model _ _ mn)fresh obs).
Qed.

Theorem compare G M n D y A t B F Z T ca i cb j (s:=slots n D y A B F Z ca i cb j)
 (mm:derives G(conditions M))(pn:derives G(nf M n(pi A B)))(decl:derives G(dec M s t))
 (arg:derives G(typed M n D y A))(safe:derives G(allowed y i))
 (subject:derives G(receipt M n y t F))(classifier:derives G(receipt M n y B Z))(observed:derives G(ty M n D F T)):
 derives G(Eq Z T).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact subject|];intros J f x h m raw rd.
 pose(M1:=rename_parameters f M).
 assert(subject1:derives J(script M1 (rn f n)(rn f y)(rn f t)(rn f F)x h))by(apply and_intro;assumption).
 pose proof(m _ classifier)as cr;rewrite ArithmeticNeutralClassifierReadback.receipt_ren in cr.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact cr|];intros K g u k m1 raw1 rd1.
 pose(fg:=fun l=>g(f l)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m m1).
 pose proof(m1 _ subject1)as pair0;rewrite ArithmeticNeutralClassifierReadback.pair_ren,!rename_term_comp in pair0.
 cbn [M1 rename_parameters map_parameters syntax_bound normal_bound syntax_table normal_table] in pair0,raw1,rd1.
 repeat rewrite rename_term_comp in pair0,raw1,rd1.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(from_scripts K (rename_parameters fg M)(rn fg n)(rn fg D)(rn fg y)(rn fg A)(rn fg t)(rn fg B)(rn fg F)(rn fg Z)
   (rn fg T)(rn fg ca)(rn fg i)(rn fg cb)(rn fg j)(rn g x)(rn g h)u k).
 - lift both mm conditions_rename.
 - pose proof(both _ pn)as p;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in p;exact p.
 - lift both decl ArithmeticFusedMarkedCalleeHistory.declaration_ren.
 - lift both arg ArithmeticFusedCompactVariableOrigin.typed_ren.
 - pose proof(both _ safe)as p;cbn[rename_formula] in p;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in p;exact p.
 - exact pair0.
 - apply and_intro;assumption.
 - lift both observed ArithmeticTypedEnvironmentSyntax.typing_rename.
Qed.
Corollary sort_code G M n D y A t B F c d ca i cb j (s:=slots n D y A B F(srt c)ca i cb j)
 (mm:derives G(conditions M))(pn:derives G(nf M n(pi A B)))(decl:derives G(dec M s t))
 (arg:derives G(typed M n D y A))(safe:derives G(allowed y i))(subject:derives G(receipt M n y t F))
 (classifier:derives G(receipt M n y B(srt c)))(observed:derives G(ty M n D F(srt d))):derives G(Eq c d).
Proof.
 eapply ArithmeticTreeDeductions.unary_injective.
 exact(compare G M n D y A t B F(srt c)(srt d)ca i cb j mm pn decl arg safe subject classifier observed).
Qed.
End ArithmeticFusedPaidClassifierAgreement.
Print Assumptions ArithmeticFusedPaidClassifierAgreement.compare.
Print Assumptions ArithmeticFusedPaidClassifierAgreement.sort_code.
