(** Move the body of a single substitution by its actual greedy edge.
    The replacement is fixed at its observed value and may still reduce. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticGuardedSubstitutionSweep ArithmeticSuperdevelopmentComparisonTables ArithmeticSuperdevelopmentSubstitutionSupply
 ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticParallelPassObservation ArithmeticProjectedRawInput ArithmeticFusedZeroSelection ArithmeticCallSyntax
 ArithmeticSourceModelWitnesses ArithmeticModelCarrier.
Module ArithmeticFusedCodomainPass.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation actual:=ArithmeticParallelPassObservation.actual.
Local Abbreviation orig W R:=(model W R(Succ W)). Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation lim:=ArithmeticSuperdevelopmentSubstitutionSupply.limit.
Local Abbreviation qry:=ArithmeticWorkerBodyParallelProgram.query. Local Abbreviation super:=ArithmeticSuperdevelopment.model. Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Ltac member xs:=unfold xs;ArithmeticFusedZeroSelection.pick.

Theorem fixed_argument G p W0 R0 W1 R1 n b c x u v Z (fp:derives G(fr p))(m0:derives G(orig W0 R0))(m1:derives G(orig W1 R1))
 (sb:sc G(Succ n)b)(sx:sc G n x)(step:derives G(actual p(Succ n)b c))(before:derives G(raw W0 R0 b x u))(after:derives G(raw W1 R1 c x v))
 (go:forall J f W R H,mv G J f->derives J(orig W R)->derives J(super W R(Succ W)H)->derives J(pass W H(rn f n)(rn f u)(rn f v))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 destruct sb as [B [T [mb bscope]]],sx as [A [S0 [ma xscope]]].
 pose(xs:=[v;u;x;x;c;b;n]). pose(L:=sum xs).
 pose(aux:=[W0;W1;p 0;p 2;B;A;lim L;qry n x x]). pose(W:=sum aux).
 eapply(ArithmeticSuperdevelopmentComparisonTables.tables G W W);intros J f R H F m mr mh ms.
 apply(go J f(rn f W)R H m mr mh).
 assert(pay:forall t,ArithmeticFusedZeroSelection.position t aux->derives J(Le(rn f t)(rn f W)))by
   (intros t inside;exact(m _ (ArithmeticFusedZeroSelection.component G aux t inside))).
 assert(sl:derives J(Le(lim(rn f L))(rn f W)))by(rewrite <-ArithmeticSuperdevelopmentSubstitutionSupply.limit_rename;apply pay;unfold aux;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]).
 pose(sq:=ArithmeticSuperdevelopmentSubstitutionSupply.square J(rn f L)_ _ _ _ _ _ ms mr mh sl sl sl).
 eapply(ArithmeticGuardedSubstitutionSweep.square_at J _ _ _ _ _(rn f n)(rn f b)(rn f c)(rn f x)(rn f x)(rn f u)(rn f v)sq).
 - intros j bound;destruct j as [|[|[|[|[|[|[|j]]]]]]];cbn[nth]in *;try(cbn in bound;lia).
   all:match goal with |-derives _ (Le(rn ?g ?a) _)=>apply(m(Le a L));unfold L,xs;ArithmeticFusedZeroSelection.pick end.
 - eapply(ArithmeticModelCarrier.original_fact J(rn f B)(rn f W));[apply pay|lift m mb model_rename|exact ms|lift m bscope fact_rename].
   unfold aux;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
 - eapply(ArithmeticModelCarrier.original_fact J(rn f A)(rn f W));[apply pay|lift m ma model_rename|exact ms|lift m xscope fact_rename].
   unfold aux;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
 - apply or_right;eapply(ArithmeticGuardedSubstitutionSweep.promote J(ArithmeticParallelPassObservation.ren f p));[lift m fp ArithmeticParallelPassObservation.frame_rename|exact mr|exact mh|apply pay|apply pay|lift m step ArithmeticParallelPassObservation.actual_rename];
   unfold aux;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
 - apply(ArithmeticSuperdevelopment.refl _ _ _ _ _ _ _ mh).
   pose proof(pay(qry n x x) ltac:(unfold aux;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]))as fit.
   unfold qry in fit;rewrite ArithmeticCallSyntax.invoke_rename in fit;exact fit.
 - eapply(ArithmeticModelCarrier.original_fact J(rn f W0)(rn f W));[apply pay|lift m m0 model_rename|exact mr|lift m before ArithmeticGuardedSubstitutionSweep.raw_ren].
   unfold aux;apply ArithmeticFusedZeroSelection.first.
 - eapply(ArithmeticModelCarrier.original_fact J(rn f W1)(rn f W));[apply pay|lift m m1 model_rename|exact mr|lift m after ArithmeticGuardedSubstitutionSweep.raw_ren].
   unfold aux;apply ArithmeticFusedZeroSelection.further,ArithmeticFusedZeroSelection.first.
Qed.
End ArithmeticFusedCodomainPass.
Print Assumptions ArithmeticFusedCodomainPass.fixed_argument.
