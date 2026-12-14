(** The classifier recovered at the original call buys the domain read
    used by the physical sort operand. The actual callee grades come
    from that call's signed declaration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticArgumentPruning ArithmeticScopedRenaming ArithmeticClauseRenaming ArithmeticDomainSyntax
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedCompactVariableOrigin ArithmeticFusedRetainedCalleeFormation
 ArithmeticSelectedStampWitness ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedQuerySource ArithmeticCapturedBinderRows
 ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticOccurrenceRouteAlternatives ArithmeticDevelopedSelectedContractum
 ArithmeticDevelopedRestoredRead ArithmeticDevelopedRootOperand ArithmeticDevelopedPhysicalNeutralLower ArithmeticDevelopedPhysicalSortLower
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRootSortReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation body:=ArithmeticFusedRetainedCalleeFormation.body_fields.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Abbreviation tabs:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation old:=ArithmeticDevelopedRootOperand.input. Local Abbreviation recovery:=ArithmeticDevelopedRestoredRead.recovery.
Local Abbreviation out:=ArithmeticDevelopedPhysicalNeutralLower.output. Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).

Lemma domain G n w k V U C A B Z (read:recovery G n w k V U C)(shape:derives G(Eq V(pi A B)))
 (go:forall J f M h,mv G J f->derives J(conditions M)->derives J(row M(rn f n)(rn f k)(rn f w)(rn f U)(rn f A)h(rn f A))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(id0:=fun i:nat=>i);assert(ext:mv G G id0)by(intros Y h;unfold id0;rewrite ArithmeticScopedRenaming.identity;exact h).
 eapply(read G id0 A B Z ext);[unfold id0;rewrite ArithmeticClauseRenaming.term_identity;exact shape|].
 intros J f M more model;unfold id0;rewrite !ArithmeticClauseRenaming.term_identity.
 intros K g ur da db next shift d c;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !rename_term_comp in d.
 eapply(go K _ (rename_parameters g M)da(join _ _ _ _ _ more next));[lift next model conditions_rename|exact d].
Qed.

Lemma run_ren q arg b i F L n y a s f:rename_formula f(run(fields q arg b i)F L n y a s)=
 run(fields(rr f q)(rn f arg)(rn f b)(rn f i))(rn f F)(rn f L)(rn f n)(rn f y)(rn f a)(rr f s).
Proof. exact(ArithmeticOccurrenceRouteAlternatives.body_ren ArithmeticDevelopedSelectedContractum.language true(fields q arg b i)F L n y a s f). Qed.

Theorem at_firing G X P w D E x U C mark arg b q F L y a i s c V B ca cb j Z
 (mp:derives G(conditions P))(mx:derives G(conditions(obs X)))(replace:derives G(ty(obs X)(w 3)D(w 5)V))
 (operand:derives G(old X w E x U mark arg b))(sort0:derives G(Eq x(srt c)))(machines:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))
 (read:recovery G(w 3)(w 5)(w 4)V U C)(classifier:derives G(Eq V(pi(s 2)B)))
 (tq:derives G(tabs q))(raw0:derives G(model(q 3)(q 2)(Succ(q 3))))(firing:derives G(run(fields q arg b i)F L(w 3)y a s))
 (decl:derives G(body P(w 3)D(s 2)(s 3)B ca i cb j))
 (go:forall J f,mv G J f->derives J(Eq(rn f(s 1))(rn f b))->
 out J(rn f(w 3))(rn f D)(rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f B)(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f y)(rename_formula f Z)):derives G Z.
Proof.
 eapply(domain G(w 3)(w 5)(w 4)V U C(s 2)B Z read classifier).
 intros J f H h more mh receipt.
 eapply(ArithmeticDevelopedPhysicalSortLower.at_run J(rx f X)(rename_parameters f P)H(rr f w)(rn f D)(rn f E)(rn f x)(rn f U)(rn f mark)
 (rn f arg)(rn f b)(rr f q)(rn f F)(rn f L)(rn f y)(rn f a)(rn f i)(rr f s)(rn f c)(rn f V)(rn f B)(rn f ca)(rn f cb)(rn f j)h).
 - lift more mp conditions_rename.
 - lift more mx conditions_rename.
 - exact mh.
 - lift more replace ArithmeticTypedEnvironmentSyntax.typing_rename.
 - pose proof(more _ operand)as received;unfold old in received|-*;cbn[rename_formula]in received;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticOccurrenceCopyDescent.move_ren in received;exact received.
 - pose proof(more _ sort0)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticArgumentPruning.unary_rename in eq0;exact eq0.
 - lift more machines ArithmeticOccurrenceCopyDescent.models_ren.
 - exact receipt.
 - pose proof(more _ tq)as table;unfold tabs in table;rewrite ArithmeticLiftedPassProgram.model_ren in table;exact table.
 - lift more raw0 model_rename.
 - lift more firing run_ren.
 - lift more decl ArithmeticFusedRetainedCalleeFormation.body_ren.
 - intros K g next eq0;unfold rr in *;repeat rewrite rename_term_comp in eq0;repeat rewrite rename_term_comp;rewrite ArithmeticDomainSyntax.rename_formula_comp;exact(go K _ (join _ _ _ _ _ more next)eq0).
Qed.
End ArithmeticDevelopedRootSortReturn.
Print Assumptions ArithmeticDevelopedRootSortReturn.at_firing.
