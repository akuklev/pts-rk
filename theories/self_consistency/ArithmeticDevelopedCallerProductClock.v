(** The two component typings of a product-valued source application occur
    two steps before the application on its own typing derivation clock. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticWorkerBodyLabelledLambda ArithmeticGreedyClassifierGrades ArithmeticFusedCompactVariableOrigin
 ArithmeticFusedSymbolicRecursiveTyping ArithmeticTypingRowDescent ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductSource
 ArithmeticFusedPathDeclarationProductClock ArithmeticFusedComponentApplicationClock ArithmeticSortedLookupExtension ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticFactTransport ArithmeticCapturedBetaEndpoint.
Module ArithmeticDevelopedCallerProductClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation old:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation occurrence:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation fields:=ArithmeticFusedPathDeclarationProductSource.fields. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.

Lemma at_product_in G P N t n D term0 T L H Z (check:derives G(conditions P))(mc:derives G(conditions N))(fit:derives G(Le t(low P)))
 (subject:derives G(old P N t n D term0 T))(shape:derives G(Eq term0(pi L H)))
 (go:forall J f prev a i b j c cv,mv G J f->derives J(Eq(rn f t)(Succ prev))->
 derives J(fields(rename_parameters f P)(rename_parameters f N)prev(rn f n)(rn f D)(rn f L)(rn f H)(rn f T)a i b j c cv)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticSortedLookupExtension.split_index G t Z).
 - intros J f ext eq0;pose proof(ext _ subject)as r;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in r.
   apply false_elim;eapply ArithmeticTypingRowDescent.no_row;[exact(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ r)))|
     eapply ArithmeticFusedPathDeclarationProductClock.retime;[exact eq0|exact(and_right _ _ _ r)]].
 - intros J f prev ext eq0;pose(Q:=rename_parameters f P).
   pose proof(ext _ subject)as r;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in r.
   pose proof(ext _ shape)as lit;cbn[rename_formula]in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
   assert(tick:derives J(Le(Succ prev)(low Q)))by(eapply left_equality;[exact eq0|exact(ext _ fit)]).
   assert(occ:derives J(occurrence Q(Succ prev)(rn f n)(rn f D)(rn f term0)(rn f T))).
   { apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ r))|eapply ArithmeticFusedPathDeclarationProductClock.retime;[exact eq0|exact(and_right _ _ _ r)]]. }
   eapply(ArithmeticFusedPathDeclarationProductSource.descend J Q(rename_parameters f N)prev(rn f n)(rn f D)(rn f term0)(rn f T)(rn f L)(rn f H)(rename_formula f Z)
    ltac:(lift ext check conditions_rename)tick ltac:(lift ext mc conditions_rename)(and_right _ _ _ (and_left _ _ _ r))occ lit).
   intros K g a i b j c cv more data;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose proof(more _ eq0)as first;cbn[rename_formula rename_term]in first;rewrite rename_term_comp in first.
   unfold Q in data;rewrite !ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in data.
   exact(go K _ (rn g prev)a i b j c cv(join _ _ _ _ _ ext more)first data).
Qed.

Lemma at_product G P t n D term0 T L H Z (check:derives G(conditions P))(fit:derives G(Le t(low P)))
 (subject:derives G(old P P t n D term0 T))(shape:derives G(Eq term0(pi L H)))
 (go:forall J f prev a i b j c cv,mv G J f->derives J(Eq(rn f t)(Succ prev))->
 derives J(fields(rename_parameters f P)(rename_parameters f P)prev(rn f n)(rn f D)(rn f L)(rn f H)(rn f T)a i b j c cv)->
 derives J(rename_formula f Z)):derives G Z.
Proof. exact(at_product_in G P P t n D term0 T L H Z check check fit subject shape go). Qed.

Definition demands G P tick n D L H grade Z:=forall J f prev a i b j c cv oldsort,mv G J f->
 derives J(Eq(rn f tick)(Succ(Succ prev)))->derives J(Eq(rn f grade)cv)->
 derives J(fields(rename_parameters f P)(rename_parameters f P)prev(rn f n)(rn f D)(rn f L)(rn f H)(srt oldsort)a i b j c cv)->
 derives J(rename_formula f Z).
Theorem at_clock G P tick n D fn x T L H code grade Z (check:derives G(conditions P))(fit:derives G(Le tick(low P)))
 (caller:derives G(old P P tick n D(app fn x)T))(shape:derives G(Eq T(pi L H)))(rank:derives G(sorted P n D T code grade))
 (go:demands G P tick n D L H grade Z):derives G Z.
Proof.
 eapply(ArithmeticFusedComponentApplicationClock.at_occurrence G P P tick n D(app fn x)T fn x Z check check fit caller(eq_reflexivity _ _)).
 intros J f pred U V ca av cb bv v h p more step parts.
 pose(Q:=rename_parameters f P).
 assert(child:derives J(old Q Q pred(rn f n)(rn f D)(rn f T)(srt cb)))by exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parts))))).
 assert(remaining:derives J(Le pred(low Q)))by(eapply ArithmeticCallBounds.forget_successor;eapply left_equality;[exact step|exact(more _ fit)]).
 pose proof(more _ shape)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 eapply(at_product J Q pred(rn f n)(rn f D)(rn f T)(srt cb)(rn f L)(rn f H)(rename_formula f Z)
 ltac:(lift more check conditions_rename)remaining child eq0).
 intros K g prev a i b j c cv next order rows;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun z=>g(f z));pose(ext:=join _ _ _ _ _ more next).
 pose proof(next _ step)as first;cbn[rename_formula rename_term]in first;rewrite rename_term_comp in first.
 pose proof(next _ (and_left _ _ _ (and_left _ _ _ child)))as typing;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in typing.
 rewrite ArithmeticArgumentPruning.unary_rename in rows.
 pose(Q1:=rename_parameters g Q);pose(out0:=and_left _ _ _ rows).
 assert(target:derives K(sorted Q1(rn g(rn f n))(rn g(rn f D))(rn g(rn f T))c cv)).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact typing];repeat first[split|apply eq_reflexivity|exact tt|exact out0]|field rows]. }
 clear out0;unfold Q1,Q in target;unfold Q in rows;rewrite ArithmeticCapturedBetaEndpoint.model_comp in target;rewrite !ArithmeticCapturedBetaEndpoint.model_comp in rows.
 repeat rewrite rename_term_comp in target;repeat rewrite rename_term_comp in rows.
 eapply(go K fg prev a i b j c cv(rn g cb)ext).
 - eapply transitivity;[exact first|apply successor;exact order].
 - eapply ArithmeticGreedyClassifierGrades.agree;[lift ext check conditions_rename|lift ext check conditions_rename|apply eq_reflexivity|lift ext rank ArithmeticWorkerBodyLabelledLambda.sorted_rename|exact target].
 - exact rows.
Qed.

Theorem at_application G X n D fn x T o L H Z (cfg:derives G(conditions(obs X)))(subject:derives G(orig X n D fn x T o))
 (product:derives G(Eq T(pi L H)))(go:demands G(obs X)(low(obs X))n D L H(o 5)Z):derives G Z.
Proof.
 pose(P:=obs X);pose(node:=and_left _ _ _ subject);pose(parts:=and_left _ _ _ (and_right _ _ _ subject)).
 assert(input:derives G(ArithmeticFusedCompactVariableOrigin.typed P n D(app fn x)T))by(apply and_intro;field node).
 assert(formed:derives G(sorted P n D T(o 4)(o 5)))by(apply and_intro;field parts).
 exact(at_clock G P(low P)n D fn x T L H(o 4)(o 5)Z cfg(reflexive _ _)(ArithmeticFusedSymbolicRecursiveTyping.initial G P n D(app fn x)T cfg input)product formed go).
Qed.
End ArithmeticDevelopedCallerProductClock.
Print Assumptions ArithmeticDevelopedCallerProductClock.at_application.
