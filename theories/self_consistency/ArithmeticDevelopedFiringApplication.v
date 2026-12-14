(** The signed source of a changing physical application is itself an
    original application. A selected variable would copy a zero-cap operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedCompactRows ArithmeticRankedRedexCases
 ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant ArithmeticLiftedPassStorage ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedIndexedQuery ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead
 ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy ArithmeticDevelopedPathInvariant ArithmeticDevelopedQueryPath ArithmeticFusedOccurrenceCopyTree
 ArithmeticDevelopedFiringOrigin ArithmeticDevelopedApplicationOrigin ArithmeticDevelopedSelectedZero ArithmeticDevelopedZeroOriginPath
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFiringApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation facts:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation edge:=ArithmeticLiftedPassRows.edge.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Lemma lift_bounds G p n t l K f (ext:ArithmeticSourceModelWitnesses.extends G K f)(b:bounds G p n t l):bounds K(ren f p)(rn f n)(rn f t)(rn f l).
Proof. destruct b as [[bn bt] bl];repeat split;rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(ext _ bn)|exact(ext _ bt)|exact(ext _ bl)]. Qed.
Theorem source G X Z P w Q U D V T oh th p q s n t l u a i j
 (allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(code n t l)i j s))
 (mp:derives G(models p))(r:derives G(ready p q))(change:derives G(edge p n t l u a))
 (b:bounds G p n t l)(app:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u)):
 derives G(shape false(s 6)).
Proof.
 pose(lim:=and_left _ _ _ (and_right _ _ _ hit)). pose(path:=and_right _ _ _ (and_right _ _ _ hit)).
 assert(initial:bounds G p(s 4)(s 8)(s 9))by(repeat split;field lim).
 pose(raw:=ArithmeticDevelopedApplicationOrigin.reflect G p q(s 4)(s 8)(s 9)n t l r initial b path app).
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ hit))).
 pose(pos:=and_right _ _ _ (and_left _ _ _ data)). pose(copy:=and_right _ _ _ (and_right _ _ _ pos)).
 assert(tables:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field allow).
 pose(choice:=ArithmeticFusedOccurrenceCopyChoice.both_shapes G false(box w)(s 3)(s 5)(w 6)(s 6)(s 7)(s 8)(s 9)(and_right _ _ _ (and_right _ _ _ tables))copy raw).
 eapply or_elim;[exact choice|apply here|apply false_elim].
 match goal with |-derives (?H::?J) _=>pose(K:=H::J);pose(pick:=and_right _ _ _ (and_right _ _ _ (here J H)))end.
 eapply(ArithmeticDevelopedSelectedZero.operand K X Z P w Q U D V T oh th _ _ _ _ _ _ _ _ _ _ _ _ _ Bot (under _ _ _ allow)(under _ _ _ data)(and_left _ _ _ pick)(and_right _ _ _ pick)).
 intros L f W R z B mv graph marked;pose(m:=fun A(h:derives G A)=>mv _ (under _ _ _ h)).
 eapply(ArithmeticDevelopedZeroOriginPath.excludes L(ren f p)(ren f q)W R z B _ _ _ _ _ (rn f n)(rn f t)(rn f l)(rn f u)(rn f a)graph marked);
 [lift m mp ArithmeticUniformStampObservers.models_ren|lift m r ArithmeticLiftedPassStorage.ready_ren|exact(lift_bounds _ _ _ _ _ _ _ m initial)|exact(lift_bounds _ _ _ _ _ _ _ m b)| |lift m change ArithmeticLiftedPassInvariant.graph_ren| |lift m lam ArithmeticFusedOccurrenceCopyHead.shape_ren].
 - pose proof(m _ path)as v;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in v;exact v.
 - pose proof(m _ non)as v;unfold Not in v;cbn[rename_formula]in v;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in v;exact v.
Qed.
End ArithmeticDevelopedFiringApplication.
Print Assumptions ArithmeticDevelopedFiringApplication.source.
