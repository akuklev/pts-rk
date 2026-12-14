(** A projected substitution with a lifted operand still starts at row
    432. Its normal endpoint supplies a read in the designated checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticTermTowerBounds ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput ArithmeticParallelPassBounds
 ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticDevelopedProjectedHistory ArithmeticDevelopedProjectedPrice
 ArithmeticDevelopedCompactPackage ArithmeticNeutralTraceReadback ArithmeticNeutralSquarePrice ArithmeticTypedSourceParallelContractum
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticLambdaWorkerProfile ArithmeticParallelRoundResources
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticConstructedStandardReadbackSyntax.
Module ArithmeticFusedBinderProjectedHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation rn:=rename_term. Local Abbreviation offer:=ArithmeticDevelopedCompactPackage.offer.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Opaque iterate.
Definition initial_size G mid n k u t y (nn:derives G(Le n(src mid)))(raw:val G(iterate 21(src mid))n k u t y):
 derives G(Le(Add n y)(ArithmeticProjectedSweepWindow.start_value mid)).
Proof. exact(ArithmeticProjectedSweepWindow.raw_size G mid n y nn(ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ raw)). Qed.
Theorem walk G e mid len v p n k u t y X (w:paid G e mid len v)(tables:derives G(ready(dst v)p))
 (nn:derives G(Le n(src mid)))(raw:val G(iterate 21(src mid))n k u t y)
 (go:forall J f z H,mv G J f->derives J(trace(rn f(dst v))(act f p)(rn f n)(rn f y)(rn f len)z H)->derives J(rename_formula f X)):derives G X.
Proof.
 destruct w as [tower upper first last rounds bound].
 eapply ArithmeticProjectedSweepTerms.within;[exact tables|exact tower|exact first|exact last|exact rounds|exact upper|
 exact(initial_size _ _ _ _ _ _ _ nn raw)|exact(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ raw)|exact go].
Qed.
Theorem row G e mid len v p K M n k u t y z H X (w:paid G e mid len v)(tables:derives G(ready(dst v)p))
 (nn:derives G(Le n(src mid)))(raw:val G(iterate 21(src mid))n k u t y)(tr:derives G(trace(dst v)p n y len z H))
 (mm:derives G(conditions M))(normal:derives G(nf M n z))(mk:derives G(conditions K))(room:derives G(ArithmeticDevelopedCompactPackage.funded v K))
 (go:offer G K n k u t y z X):derives G X.
Proof.
 pose(first:=ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ w).
 pose(s:=transitive _ _ _ _(initial_size _ _ _ _ _ _ _ nn raw)first).
 pose(nt:=transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right G n y)s).
 pose(yt:=transitive _ _ _ _(ArithmeticDigitBounds.extend_left G n y)s).
 pose(price:=ArithmeticDevelopedProjectedPrice.fee _ _ _ _ _ _ _ _ tr).
 assert(base:derives G(Le(src mid)(dst v))).
 {eapply transitive;[unfold src,ArithmeticProjectedSweepWindow.start_value;apply(height_monotone 256 432);lia|exact first]. }
 assert(sy:derives G(Le(iterate 153(iterate 21(src mid)))(syntax_bound K))).
 { eapply transitive;[apply monotone,monotone;exact base|unfold dst;rewrite <-!iterate_add;eapply transitive;[apply(height_monotone _ 850);lia|exact(and_left _ _ _ room)]]. }
 eapply(ArithmeticDevelopedCompactPackage.install G K _ _ (iterate 850 v)(ArithmeticNeutralTraceReadback.budget(shared(dst v)p)n z len v)n k u t y z X mk
 (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ raw)sy(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ raw));[|exact price|exact(and_left _ _ _ room)|exact(and_right _ _ _ room)|exact go].
 eapply ArithmeticNeutralTraceReadback.read;[exact(ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tables)|exact mm|exact normal|exact(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ raw)| | | |].
 - eapply transitive;[exact nt|unfold dst;apply height_monotone;lia].
 - eapply transitive;[exact yt|unfold dst;apply height_monotone;lia].
 - eapply transitive;[exact yt|apply ArithmeticParallelRoundResources.global_bound].
 - exact(ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ _(and_left _ _ _ tr)).
Qed.
End ArithmeticFusedBinderProjectedHistory.
Print Assumptions ArithmeticFusedBinderProjectedHistory.walk.
Print Assumptions ArithmeticFusedBinderProjectedHistory.row.
