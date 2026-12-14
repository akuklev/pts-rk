(** Reconstruct a ReadN in the designated checker using the depth, the
    physical component and its original script as the three size inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier
 ArithmeticModelCarrier ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticStandardOffsetSetup ArithmeticStandardOffsetCarrier
 ArithmeticOffsetReadbackInput ArithmeticFixedStandardReadback ArithmeticStandardReadbackBudget ArithmeticFusedIndexedApplicationReplay
 ArithmeticDevelopedComponentReadback ArithmeticDevelopedComponentPaidRead ArithmeticDevelopedComponentNormal ArithmeticDevelopedClassifierNormalPath
 ArithmeticDevelopedClassifierTravel ArithmeticFusedSymbolicVectorCode ArithmeticProjectedBinderHeight ArithmeticTermTowerBounds ArithmeticTypedSourcePackets
 ArithmeticHereditaryNormalSetup ArithmeticCapturedBetaEndpoint ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticDevelopedComponentChecker.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation sp:=ArithmeticTypingOffsetParameters.standards. Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation obs:=ArithmeticDevelopedComponentReadback.observed.
Local Abbreviation dep:=ArithmeticDevelopedClassifierNormalPath.depth. Local Abbreviation slot:=ArithmeticDevelopedClassifierNormalPath.slot.
Local Abbreviation code:=(ArithmeticFusedSymbolicVectorCode.code 6). Local Abbreviation cert:=ArithmeticDevelopedClassifierTravel.certificate.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition inputs G q n t j z(m:derives G(cfg q))(p:derives G(obs q n t j z)):
 derives G(ArithmeticStandardReadbackBudget.inputs(ArithmeticFusedIndexedApplicationReplay.fields(sp q)n t j z)).
Proof.
 pose(ms:=ArithmeticTypingOffsetSetup.standard_conditions _ _ m). pose(mo:=ArithmeticTypingOffsetSetup.source_original _ _ m).
 pose(mn:=ArithmeticTypingOffsetSetup.source_auxiliary _ _ m). pose(fit:=ArithmeticOffsetReadbackInput.source_capacity _ _ _ (ArithmeticTypingOffsetSetup.readback_input_capacity _ _ m)).
 pose(ro:=ArithmeticStandardOffsetCarrier.source_model _ _ ms);pose(ra:=ArithmeticStandardOffsetCarrier.source_auxiliary _ _ ms).
 pose(tail0:=and_right _ _ _ p).
 apply and_intro;[|exact(ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal _ fit fit mo ro mn ra(and_left _ _ _ p))].
 apply and_intro;[exact ro|apply and_intro;[exact ra|apply and_intro;[exact(ArithmeticStandardOffsetSetup.source_path _ _ ms)|apply and_intro;[exact(ArithmeticStandardOffsetSetup.source_standard _ _ ms)|]]]].
 apply and_intro;[|exact(and_left _ _ _ tail0)].
 exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ ArithmeticCheckerProgram.Scope _ fit mo ro(and_left _ _ _ (and_right _ _ _ tail0))).
Qed.
Definition price M w:=And(Le(it 552 w)(syntax_bound M))(Le(it 552 w)(normal_bound M)).
Lemma price_ren M w f:rename_formula f(price M w)=price(rename_parameters f M)(rn f w).
Proof. unfold price;cbn[rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Opaque ArithmeticTermTowerBounds.iterate.
Theorem fixed G M q w n t j z(m:derives G(conditions M))(q0:derives G(cfg q))(data:derives G(obs q n t j z))
 (nw:derives G(Le n w))(tw:derives G(Le t w))(jw:derives G(Le j w))(room:derives G(price M w)):
 derives G(ArithmeticFixedStandardReadback.result n t j z(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Proof.
 pose proof(ArithmeticFixedStandardReadback.tower_bound G w n t j nw tw jw)as b;rewrite ArithmeticProjectedBinderHeight.readback_cost in b.
 eapply(ArithmeticFixedStandardReadback.construct G(ArithmeticFusedIndexedApplicationReplay.fields(sp q)n t j z)_ _ _ _ (inputs _ _ _ _ _ _ q0 data)(original_model _ _ m)(normal_model _ _ m)).
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact b|exact(and_left _ _ _ room)]].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[apply ArithmeticDigitBounds.extend_left|
   eapply transitive;[exact b|exact(and_right _ _ _ room)]]].
Qed.
Definition result G M n t d target:=forall J f z j script,mv G J f->derives J(Le j(rn f d))->
 derives J(Le script(ArithmeticStandardReadbackBudget.normal_bound(rn f n)(rn f t)j))->
 derives J(read(rename_parameters f M)(rn f n)(rn f t)script z)->derives J(rename_formula f target).
Theorem in_checker G c P M start stop d z w target(mp:derives G(conditions P))(mm:derives G(conditions M))(route:cert G(code start)(code stop))
 (source:derives G(read P(dep c(start 0))(start(slot c))d z))(room:derives G(price M w))
 (nw:derives G(Le(dep c(stop 0))w))(tw:derives G(Le(stop(slot c))w))(dw:derives G(Le d w))
 (go:result G M(dep c(stop 0))(stop(slot c))d target):derives G target.
Proof.
 eapply(ArithmeticDevelopedComponentPaidRead.from_read G c P start stop d z target mp route source).
 intros J f q y j a q0 fee data;pose(M0:=rename_parameters f M);pose(n:=rn f(dep c(stop 0)));pose(t:=rn f(stop(slot c))).
 pose proof(a _ mm)as m0;rewrite conditions_rename in m0. pose proof(a _ room)as funds;rewrite price_ren in funds.
 pose(out:=fixed J M0 q(rn f w)n t j y m0 q0 data(a _ nw)(a _ tw)(transitive _ _ _ _ fee(a _ dw))funds).
 eapply ex_elim;[exact out|].
 match goal with |-derives (?B::?L) _=>pose(b:=ArithmeticSourceModelWitnesses.under_binder J B);pose(row:=here L B);pose(L0:=B::L)end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(b _ fee)as fee1;cbn[rename_formula]in fee1;rewrite rename_term_comp in fee1.
 pose proof(and_left _ _ _ row)as bound;pose proof(and_right _ _ _ row)as actual.
 eapply(go _ _ (rn S y)(rn S j)(Var 0)(join _ _ _ _ _ a b)fee1).
 - change(derives L0 (Le(Var 0)(rn S(ArithmeticStandardReadbackBudget.normal_bound n t j))))in bound.
   rewrite ArithmeticStandardReadbackBudget.normal_bound_rename in bound;unfold n,t in bound;rewrite !rename_term_comp in bound;exact bound.
 - unfold read;unfold M0,n,t in actual;change(derives L0 (read(rename_parameters S(rename_parameters f M))(rn S(rn f(dep c(stop 0))))(rn S(rn f(stop(slot c))))(Var 0)(rn S y)))in actual.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in actual;exact actual.
Qed.
End ArithmeticDevelopedComponentChecker.
Print Assumptions ArithmeticDevelopedComponentChecker.in_checker.
