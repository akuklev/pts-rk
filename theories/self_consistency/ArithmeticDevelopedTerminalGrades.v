(** The original selected variable's own product at the terminal application
    supplies the two grades read from a lambda operand, even below binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticPairDeductions
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedGradeFunctionality ArithmeticTypedProductGrades
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopySweepChain ArithmeticFusedOccurrenceCopySweepCode ArithmeticOccurrenceRouteAlternatives
 ArithmeticSelectedLambdaComparison ArithmeticSelectedStampWitness ArithmeticRankedLookupInterfaces ArithmeticOriginalApplicationOccurrences ArithmeticWorkerBodyLabelledLambda
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedOffsetPrefix ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedSelectedContext ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedQuerySource ArithmeticFusedPathDeclarationVariableLaw
 ArithmeticFusedPathDeclarationSelectedQuery ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedTerminalGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar).
Local Abbreviation bd:=ArithmeticTypedProductGrades.bounds. Local Abbreviation md:=ArithmeticRankedRedexCases.model_at. Local Abbreviation mark:=ArithmeticRankedRedexCases.entry.
Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation side:=ArithmeticFusedOccurrenceCopySweepCode.side.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation law:=ArithmeticFusedPathDeclarationVariableLaw.law.
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Lemma bounds_at_side G p d n t l g h i j vals (table:derives G(md p))(root:derives G(mark p d n t l g h))(read:derives G(side(p 0)(p 1)n t l i j vals 0)):derives G(bd i j g).
Proof.
 eapply(ArithmeticRankedRedexCases.invert G p d n t l g h _ table root);intros K f mv k s b ed en et el eg eh checks children.
 pose proof(mv _ read)as rr0;rewrite ArithmeticFusedOccurrenceCopySweepChain.side_ren in rr0.
 pose(e:=transitivity _ _ _ _ et(and_left _ _ _ rr0)).
 destruct k as [[]|[]|[]];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact e];discriminate].
 pose(P:=rr f p). pose(labels:=transitivity _ _ _ _ el(and_left _ _ _ (and_right _ _ _ rr0))).
 pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ e).
 pose(mark_eq:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ labels)).
 pose(dom:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ labels)).
 pose(M:=ArithmeticRankedOccurrenceInduction.lift_model G p K f mv table).
 assert(brow:derives K(mark P(s 0)(Succ(s 1))(rn f(vals 1))(rn f(vals 4))(s 7)(s 9)))by(eapply ArithmeticFactTransport.transport;[|exact(snd children)];repeat first[split|exact tt|apply eq_reflexivity|exact body|exact mark_eq]).
 pose(bg:=ArithmeticRankedGradeFunctionality.unique K P P(s 0)(Succ(s 1))(rn f(vals 5))(Succ(rn f n))(rn f(vals 1))(rn f(vals 4))(s 7)(s 9)(rn f j)(rn f(vals 6))M M brow(and_right _ _ _ (and_right _ _ _ rr0))).
 rewrite ArithmeticTypedProductGrades.bounds_rename;apply and_intro;eapply right_equality;[exact eg| |exact eg|];eapply left_equality;
 [apply successor;exact dom|exact(and_left _ _ _ checks)|exact bg|exact(and_left _ _ _ (and_right _ _ _ checks))].
Qed.
Theorem from_read G p d n t l g h i j (table:derives G(md p))(root:derives G(mark p d n t l g h))(read:derives G(read0 p n t l i j)):derives G(bd i j g).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true p t l n i j);[exact read|].
 intros K f s mv _ row;rewrite ArithmeticTypedProductGrades.bounds_rename.
 eapply(bounds_at_side K(rr f p)(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h)(rn f i)(rn f j)s(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv table));[unfold mark in root|-*;lift mv root ArithmeticRankedRedexProgram.fact_rename|exact row].
Qed.
Definition fields N E b name (o:nat->term)k:=nth k[N;E;b;name;o 0;o 1;o 2;o 3;o 4;o 5]Zero.
Theorem with_input G X P w N E b c n y f x T o target
 (ck:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))
 (loc:derives G(anchor X P w N E b c n y))(orig:derives G(original X N E f x T o))
 (pick:derives G(picked(box w)c f))(go:forall J h name,ArithmeticSourceModelWitnesses.extends G J h->
 derives J(ArithmeticFusedPathDeclarationVariableLaw.input(rx h X)(rr h w)(fields(rn h N)(rn h E)(rn h b)name(rr h o)))->derives J(rename_formula h target)):derives G target.
Proof.
 pose(ty:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ orig)))). pose(st:=and_right _ _ _ loc).
 eapply(ArithmeticFusedPathDeclarationSelectedQuery.named G(obs X)(box w)N E c f(pi(o 0)(o 1))_ ck machine pick ty).
 intros J h name mv lit nat0.
 pose(Y:=rx h X). pose(v:=rr h w). pose(r:=rr h o).
 assert(ty0:derives J(typed(obs Y)(rn h N)(rn h E)(var name)(pi(r 0)(r 1))))by(pose proof(mv _ ty)as z;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in z;eapply ArithmeticFactTransport.transport;[|exact z];repeat first[split|exact tt|apply eq_reflexivity|exact lit]).
 assert(nn:derives J(num(obs Y)name(Add(v 4)(rn h b))))by(eapply ArithmeticFactTransport.transport;[|exact nat0];repeat first[split|exact tt|apply eq_reflexivity|exact(mv _ (and_left _ _ _ loc))]).
 eapply(go J h name mv).
 apply and_intro;[exact(mv _ (and_left _ _ _ st))|apply and_intro;[|apply and_intro;[exact ty0|apply and_intro;[exact nn|]]]].
 - pose(pref:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ st)));lift mv pref ArithmeticTypedOffsetPrefix.state_rename.
 - assert(gs:derives G(ArithmeticRankedLookupInterfaces.grades(obs X)N E(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by(field(and_left _ _ _ orig)).
   lift mv gs ArithmeticRankedLookupInterfaces.grades_ren.
Qed.
Theorem terminal G X P w N E b c n y f x T o
 (ck:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(machine:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))
 (paid:derives G(law X w))(loc:derives G(anchor X P w N E b c n y))(orig:derives G(original X N E f x T o))
 (pick:derives G(picked(box w)c f))(lambda:derives G(shape true(w 5))):derives G(read0(src X)(w 3)(w 5)(w 6)(o 3)(o 5)).
Proof.
 eapply(with_input G X P w N E b c n y f x T o _ ck machine loc orig pick);intros J h name mv row;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 eapply(ArithmeticFusedPathDeclarationVariableLaw.apply_at J(rx h X)(rr h w)(fields(rn h N)(rn h E)(rn h b)name(rr h o)));
 [lift mv paid ArithmeticFusedPathDeclarationVariableLaw.law_ren|exact row|lift mv lambda ArithmeticFusedOccurrenceCopyHead.shape_ren].
Qed.
End ArithmeticDevelopedTerminalGrades.
Print Assumptions ArithmeticDevelopedTerminalGrades.from_read.
Print Assumptions ArithmeticDevelopedTerminalGrades.terminal.
