(** Scope at the physical copied argument, including its first decorated
    sweep. The original variable application supplies the argument scope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDomainSyntax ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTypedEnvironmentSyntax ArithmeticProjectedRawInput ArithmeticScopeViews ArithmeticFusedSymbolicClassifierSite ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticFusedSymbolicScopedPass ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticRetainedRouteSyntax ArithmeticFusedSymbolicSelectedFire
 ArithmeticOccurrenceCopyDescent ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality ArithmeticLiftedPassProgram ArithmeticGuardedSubstitutionSweep
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassObservation.
Module ArithmeticFusedCopiedFiringScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation var:=(unary TVar). Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sc_up:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation hit:=ArithmeticFusedSymbolicSelectedFire.joined. Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw.

Theorem at_copy G X p K n D A body B c x U V s weight xl outer t tag z r left m u a x0 b0 y b v label Z
 (mx:derives G(conditions(obs X)))(mk:derives G(ArithmeticOccurrenceCopyDescent.models K))
 (tp:derives G(tables(pass p)))(mat:derives G(model((pass p)3)((pass p)2)(Succ((pass p)3))))
 (src:derives G(orig X(Succ n)(xt D(pi A B))(var c)x(pi U V)s))(fn:derives G(ty(obs X)n D(lam A body)(pi A B)))
 (event:derives G(hit p K Zero(lam A body)weight x xl outer t tag z n body r left m u a x0 b0 y b v label))
 (use:forall J f,mv G J f->sc J(rn f n)(rn f v)->sc J(Succ(rn f n))(rn f body)->sc J(Succ(rn f n))(rn f B)->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 pose (child:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ src)))).
 pose (im:=and_left _ _ _ event). pose (sub:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ im))).
 pose (edge:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ event))).
 eapply (ArithmeticFusedSymbolicClassifierSite.scopes G(obs X)n D(lam A body)A B x(xt D(pi A B))(s 0)Z mx fn child).
 intros J f m0 scope0 sb sx.
 rewrite ArithmeticBinaryConstructors.binary_rename in scope0.
 assert (st:sc J(Succ(rn f n))(rn f body)).
 { destruct scope0 as [W[R [mr scoped]]];exists W,R;split;[exact mr|].
   exact (and_right _ _ _ (ArithmeticScopeViews.node_children J ArithmeticBinaryConstructors.LamNode W R(rn f n)(rn f A)(rn f body)mr scoped)). }
 pose proof(m0 _ sub)as raw0;change (derives J(rename_formula f(raw(K 0)(K 1)x(lam A body)x0))) in raw0;
 rewrite ArithmeticGuardedSubstitutionSweep.raw_ren,ArithmeticBinaryConstructors.binary_rename in raw0.
 eapply (ArithmeticFusedSymbolicClassifierAdvance.scope_of J(rn f(K 0))(rn f(K 1))(rn f n)(rn f x)(lam(rn f A)(rn f body))(rn f x0)_
   ltac:(lift m0 (and_left _ _ _ mk) model_rename)raw0 scope0 sx).
 intros C g more sx0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (both:=join _ _ _ _ _ m0 more). pose(fg:=fun i=>g(f i)).
 repeat rewrite rename_term_comp in sx0.
 pose proof(both _ tp)as tp1;unfold tables in tp1;cbn [rename_formula] in tp1;rewrite ArithmeticLiftedPassProgram.model_ren in tp1.
 eapply (ArithmeticFusedSymbolicScopedPass.realize C(ren fg(pass p))(rn fg n)(rn fg x0)(rn fg b0)(rn fg v)(rn fg label)_
   tp1 ltac:(lift both mat model_rename)ltac:(lift both edge ArithmeticLiftedPassFunctionality.seen_ren)sx0).
 intros H h q last fq seen vsc;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (rest:=join _ _ _ _ _ more last).
 pose proof(sc_up _ _ _ _ _ rest st)as tst;pose proof(sc_up _ _ _ _ _ rest sb)as tsb.
 cbn [rename_term] in tst,tsb;repeat rewrite rename_term_comp in tst,tsb.
 unfold fg in vsc;repeat rewrite rename_term_comp in vsc.
 exact (use H _ (join _ _ _ _ _ both last)vsc tst tsb).
Qed.
End ArithmeticFusedCopiedFiringScope.
Print Assumptions ArithmeticFusedCopiedFiringScope.at_copy.
