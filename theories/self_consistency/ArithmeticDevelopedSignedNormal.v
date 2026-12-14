(** Observe a zero-level ranked occurrence in the chosen checker. Its
    syntax and normal tables pay for the actual scope query alone. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticNormalizedModelExistence ArithmeticRankedRedexProgram ArithmeticRankedRedexZero ArithmeticZeroStampObservation ArithmeticNormalCarrier
 ArithmeticAuxiliaryScope ArithmeticScopePolynomialRecovery ArithmeticRawNormalRecoverySyntax ArithmeticRawNormalRecovery ArithmeticProjectedRawInput
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer ArithmeticDevelopedNormalClass ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedSignedNormal.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation rank:=ArithmeticRankedRedexProgram.model. Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation normal:=ArithmeticNormalizedFacts.model. Local Abbreviation lim:=ArithmeticNormalCarrier.limit.
Local Abbreviation sc:=ArithmeticScopePolynomialRecovery.capacity. Local Abbreviation fl:=ArithmeticRawNormalRecoverySyntax.limit.
Local Abbreviation query n t:=(invoke Scope[n;t]).
Definition price M n t:=And(Le(sc(query n t))(syntax_bound M))(Le(fl(query n t))(normal_bound M)).
Lemma price_ren M n t f:rename_formula f(price M n t)=price(rename_parameters f M)(rn f n)(rn f t).
Proof. unfold price;cbn[rename_formula];rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticRawNormalRecoverySyntax.limit_rename,ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition in_tables G M W R V Z n t l g h T B U
 (target:derives G(ArithmeticTypedSourceTransfer.models M))(raw:derives G(model W R(Succ W)))(ranked:derives G(rank V R(Succ W)Z))
 (row:derives G(mark Z V Zero n t l g h))(aux:derives G(normal(lim V)R(Succ W)T(Succ(lim V))))
 (scope:derives G(model B U(Succ B)))(bw:derives G(Le W B))(bt:derives G(Le(query n t)B))(paid:derives G(price M n t)):derives G(nf M n t).
Proof.
 pose(p:=ArithmeticZeroStampObservation.slots V Z W R V T).
 pose(found:=ArithmeticRankedRedexZero.normal G p n t l g h(and_intro _ _ _ ranked(and_intro _ _ _ aux(reflexive _ _)))row).
 pose(rawnf:=found).
 pose(scope0:=ArithmeticAuxiliaryScope.normal_scope G true(lim V)W B R T U n t bw raw scope aux rawnf bt).
 pose(dst:=ArithmeticScopePolynomialRecovery.recover G B U(syntax_bound M)(syntax_table M)(query n t)n t scope(and_left _ _ _ target)(and_left _ _ _ paid)scope0(reflexive _ _)).
 exact(ArithmeticRawNormalRecovery.recover G true(lim V)R(Succ W)T(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)(query n t)n t aux(and_left _ _ _ target)(and_right _ _ _ target)
 (and_right _ _ _ paid)rawnf dst(reflexive _ _)).
Qed.
Theorem from_stamp G M W R V Z n t l g h(target:derives G(ArithmeticTypedSourceTransfer.models M))(raw:derives G(model W R(Succ W)))(ranked:derives G(rank V R(Succ W)Z))
 (row:derives G(mark Z V Zero n t l g h))(paid:derives G(price M n t)):derives G(nf M n t).
Proof.
 eapply ex_elim;[exact(ArithmeticNormalizedModelExistence.exists_model G(lim V)R(Succ W)(Succ(lim V)))|].
 match goal with |-derives (?F::?K) _=>pose(J:=F::K);pose(a:=ArithmeticSourceModelWitnesses.under_binder G F);pose proof(and_right _ _ _ (here K F))as aux end.
 unfold shift_formula;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose(base:=Add(rn S W)(query(rn S n)(rn S t))).
 eapply(ArithmeticProjectedRawInput.fresh J base);intros K f U b sc0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose proof(a _ target)as m0;rewrite ArithmeticTypedSourceTransfer.models_rename in m0. pose proof(a _ raw)as r0;rewrite model_rename in r0.
 pose proof(a _ ranked)as z0;rewrite ArithmeticRankedRedexProgram.model_rename in z0.
 pose proof(a _ row)as e0;rewrite ArithmeticRankedRedexProgram.fact_rename in e0.
 pose proof(a _ paid)as p0;rewrite price_ren in p0.
 change(derives J(normal(rn S(lim V))(rn S R)(Succ(rn S W))(Var 0)(Succ(rn S(lim V)))))in aux.
 rewrite ArithmeticNormalCarrier.limit_rename in aux.
 eapply(in_tables K(rename_parameters f(rename_parameters S M))(rn f(rn S W))(rn f(rn S R))(rn f(rn S V))(rn f(rn S Z))(rn f(rn S n))(rn f(rn S t))
 (rn f(rn S l))(rn f(rn S g))(rn f(rn S h))(rn f(Var 0))(rn f base)U);
 [lift b m0 ArithmeticTypedSourceTransfer.models_rename|lift b r0 model_rename|lift b z0 ArithmeticRankedRedexProgram.model_rename|lift b e0 ArithmeticRankedRedexProgram.fact_rename|
 pose proof(b _ aux)as aux1;rewrite ArithmeticNormalizedFacts.model_rename,ArithmeticNormalCarrier.limit_rename in aux1;exact aux1|exact sc0|
 apply(b(Le(rn S W)base));apply ArithmeticAdditionCancellation.extend_right|
 pose proof(b _ (ArithmeticDigitBounds.extend_left J(rn S W)(query(rn S n)(rn S t))))as query0;cbn[rename_formula]in query0;rewrite ArithmeticCallSyntax.invoke_rename in query0;exact query0|
 lift b p0 price_ren].
Qed.
Theorem from_mark G M W R V Z n t l(target:derives G(ArithmeticTypedSourceTransfer.models M))(raw:derives G(model W R(Succ W)))(ranked:derives G(rank V R(Succ W)Z))
 (row:derives G(ArithmeticDevelopedNormalClass.normal V Z n t l))(paid:derives G(price M n t)):derives G(nf M n t).
Proof.
 eapply(ArithmeticDevelopedNormalClass.open_normal G V Z n t l _ row);intros J f g h more mark0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 eapply(from_stamp J(rename_parameters f M)(rn f W)(rn f R)(rn f V)(rn f Z)(rn f n)(rn f t)(rn f l)g h);
 [lift more target ArithmeticTypedSourceTransfer.models_rename|lift more raw model_rename|lift more ranked ArithmeticRankedRedexProgram.model_rename|exact mark0|lift more paid price_ren].
Qed.
End ArithmeticDevelopedSignedNormal.
Print Assumptions ArithmeticDevelopedSignedNormal.from_mark.
