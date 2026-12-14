(** The physical beta whose copied source operand is a sort. Buy the
    checker for its typing, recover its unchanged mark, and construct
    the two reads and the resulting dependency-typed lower row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticOperationLeaves ArithmeticTypedSort
 ArithmeticFusedSpineImages ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedCompactVariableOrigin
 ArithmeticSourceModelWitnesses ArithmeticDevelopedRootSortOperand ArithmeticDevelopedRestoredClassifier ArithmeticDevelopedPhysicalNeutralLower
 ArithmeticFusedRetainedCalleeFormation ArithmeticDevelopedRootOperand ArithmeticDevelopedSelectedContractum ArithmeticSelectedStampWitness
 ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality
 ArithmeticCapturedBinderRows ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPhysicalSortLower.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation srt:=(unary TSort).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation body:=ArithmeticFusedRetainedCalleeFormation.body_fields. Local Abbreviation out:=ArithmeticDevelopedPhysicalNeutralLower.output.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tabs:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation raw M op xs:=(fact(syntax_table M)(Succ(syntax_bound M))op xs). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].

Lemma fixed G W R k w x c arg q n mark z l (mr:derives G(model W R(Succ W)))(copy:derives G(fact R(Succ W)Substitute[k;w;x;arg]))
 (sort0:derives G(Eq x(srt c)))(tab:derives G(tabs q))(step:derives G(seen q n arg mark z l)):derives G(And(Not(lam z))(Eq l mark)).
Proof.
 assert(copied:derives G(Eq arg(srt c))).
 { eapply ArithmeticOperationLeaves.substitution_sort_value;[exact mr|eapply ArithmeticFactTransport.transport;[|exact copy];eqs]. }
 assert(st:derives G(seen q n(srt c)mark z l))by(eapply ArithmeticFactTransport.transport;[|exact step];eqs).
 pose(leaf:=ArithmeticDevelopedRootSortOperand.sweep G q n c mark z l tab st).
 apply and_intro;[eapply ArithmeticFusedSpineImages.transfer;[apply symmetry;exact(and_left _ _ _ leaf)|apply ArithmeticTypedSort.not_lambda]|exact(and_right _ _ _ leaf)].
Qed.

Lemma purchase G P H n D w V N E x U k c arg b z l q W R A Z
 (mp:derives G(conditions P))(mh:derives G(conditions H))(replace:derives G(ty P n D w V))(old:derives G(ty P N E x U))
 (sort0:derives G(Eq x(srt c)))(model0:derives G(model W R(Succ W)))(copy:derives G(fact R(Succ W)Substitute[k;w;x;arg]))
 (domain:derives G(raw H Substitute[k;w;U;A]))(tab:derives G(tabs q))(step:derives G(seen q n arg b z l))
 (go:forall J f M,mv G J f->derives J(conditions M)->derives J(typed M(rn f n)(rn f D)(rn f z)(rn f A))->
 derives J(Not(lam(rn f z)))->derives J(Eq(rn f l)(rn f b))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(stable:=fixed G W R k w x c arg q n b z l model0 copy sort0 tab step).
 eapply(ArithmeticDevelopedRestoredClassifier.supply G P Z);intros J f M more mm wide cash.
 pose proof(more _ tab)as tq;unfold tabs in tq;rewrite ArithmeticLiftedPassProgram.model_ren in tq.
 pose proof(more _ sort0)as shape;cbn[rename_formula]in shape;rewrite ArithmeticArgumentPruning.unary_rename in shape.
 pose(leaf:=ArithmeticDevelopedRootSortOperand.at_sort J(rename_parameters f P)M(rename_parameters f H)(rn f n)(rn f D)(rn f w)(rn f V)(rn f N)(rn f E)
 (rn f x)(rn f U)(rn f k)(rn f c)(rn f arg)(rn f b)(rn f z)(rn f l)(rr f q)(rn f W)(rn f R)(rn f A)
 ltac:(lift more mp conditions_rename)mm ltac:(lift more mh conditions_rename)wide cash ltac:(lift more replace ArithmeticTypedEnvironmentSyntax.typing_rename)
 ltac:(lift more old ArithmeticTypedEnvironmentSyntax.typing_rename)shape ltac:(lift more model0 model_rename)ltac:(lift more copy fact_rename)
 ltac:(lift more domain fact_rename)tq ltac:(lift more step ArithmeticLiftedPassFunctionality.seen_ren)).
 eapply(go J f M more mm(and_left _ _ _ leaf));[|exact(and_right _ _ _ leaf)].
 pose proof(more _ (and_left _ _ _ stable))as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no;exact no.
Qed.

Theorem at_run G X P H w D E x U mark arg b q F L y a i s c V B ca cb j h Z
 (mp:derives G(conditions P))(mx:derives G(conditions(obs X)))(mh:derives G(conditions H))
 (replace:derives G(ty(obs X)(w 3)D(w 5)V))(old:derives G(ArithmeticDevelopedRootOperand.input X w E x U mark arg b))(sort0:derives G(Eq x(srt c)))
 (machines:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))(domain:derives G(row H(w 3)(w 4)(w 5)U(s 2)h(s 2)))
 (tq:derives G(tabs q))(raw0:derives G(model(q 3)(q 2)(Succ(q 3))))(firing:derives G(run(fields q arg b i)F L(w 3)y a s))
 (decl:derives G(body P(w 3)D(s 2)(s 3)B ca i cb j))
 (go:forall J f,mv G J f->derives J(Eq(rn f(s 1))(rn f b))->
 out J(rn f(w 3))(rn f D)(rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f B)(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f y)(rename_formula f Z)):derives G Z.
Proof.
 pose(tail0:=and_right _ _ _ (and_right _ _ _ firing)).
 eapply(purchase G(obs X)H(w 3)D(w 5)V(w 0)E x U(w 4)c arg b(s 0)(s 1)q((box w)0)((box w)1)(s 2)Z mx mh replace
 (and_left _ _ _ (and_left _ _ _ old))sort0(and_left _ _ _ machines)(and_left _ _ _ (and_right _ _ _ old))(and_left _ _ _ domain)tq(and_left _ _ _ tail0)).
 intros J f M more mm typed0 nl mark0.
 eapply(ArithmeticDevelopedPhysicalNeutralLower.at_contractum J(rename_parameters f P)M(rn f(w 3))(rn f D)(rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f B)
 (rn f ca)(rn f i)(rn f cb)(rn f j)(rn f y)(rn f(q 3))(rn f(q 2))_ ltac:(lift more mp conditions_rename)mm
 ltac:(lift more decl ArithmeticFusedRetainedCalleeFormation.body_ren)typed0 nl ltac:(lift more raw0 model_rename)).
 - lift more (and_left _ _ _ (and_right _ _ _ tail0)) fact_rename.
 - exact(go J f more mark0).
Qed.
End ArithmeticDevelopedPhysicalSortLower.
Print Assumptions ArithmeticDevelopedPhysicalSortLower.at_run.
