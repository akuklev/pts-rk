(** The original application supplies both component sort judgments for
    the signed physical history of its hidden operator type. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer
 ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticProjectedSweepWindow
 ArithmeticParallelPassBounds ArithmeticProjectedSweepTerms ArithmeticProjectedNormalSweeps ArithmeticTypedSourceParallelContractum ArithmeticTermTowerBounds
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicOffsetRoot ArithmeticDevelopedCapturedHistory
 ArithmeticDevelopedClassifiedProduct ArithmeticCapturedApplicationOrigin ArithmeticFusedSelectedQueryCall ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticFusedBinderLexicalScene ArithmeticFusedBinderCapturedHistory ArithmeticFusedPathDeclarationProductRanks.
Module ArithmeticFusedBinderProductHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.TransportLift EAProofTactics.ProjectField.

Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result. Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pi:=(binary TPi). Local Abbreviation source:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation offer:=ArithmeticFusedBinderCapturedHistory.offer.
Definition carry G mid v pass n k u T d len X J f (m:mv G J f)(go:offer G mid v pass n k u T d len X):
 offer J(moved f mid)(rn f v)(act f pass)(rn f n)(rn f k)(rn f u)(rn f T)(rn f d)(rn f len)(rename_formula f X).
Proof.
 intros K g y z L p l h more raw live stamp tr;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedApplicationOrigin.moved_comp in raw;repeat rewrite rename_term_comp in raw;repeat rewrite rename_term_comp in live;repeat rewrite rename_term_comp in stamp.
 eapply(go K _ y z L p l h(join _ _ _ _ _ m more)raw);[|exact stamp|].
 - erewrite <-ArithmeticFusedSelectedQueryCall.active_control;[exact live|intro j].
   destruct j as [|[|[|[|[|[|[|[|j]]]]]]]];unfold ArithmeticTypedSourceParallelContractum.shared;cbn [nth];unfold act;repeat rewrite rename_term_comp;reflexivity.
 - unfold trace,act in tr|-*;repeat rewrite rename_term_comp in tr;exact tr.
Qed.
Theorem application G e mid len v pass K N F T R budget r n k C D u j f a result U B c cv d dv x hc ha X (w:paid G e mid len v)
 (fund:derives G(ArithmeticSourceStageConstruction.funded e mid))(rs:ArithmeticFusedPathDeclarationProductRanks.resources G(at_model mid)K N F T R budget v r)
 (place:derives G(ArithmeticFusedBinderLexicalScene.scene(at_model mid)F v r n k C D u))
 (root:derives G(Le(r 2)(ArithmeticProjectedSweepWindow.source mid)))(tables:derives G(ready(dst v)pass))
 (src:derives G(source(at_model mid)N j(Succ n)C f a result U B c cv d dv x hc ha))
 (go:offer G mid v pass n k u(pi U B)(r 8)len X):derives G X.
Proof.
 pose(oper:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src))).
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mq:=and_left _ _ _ rd). pose(mm:=and_left _ _ _(and_right _ _ _ rd)).
 eapply(ArithmeticDevelopedClassifiedProduct.formed G(at_model mid)(target F T R)v(Succ n)C f U B c cv d dv X mq mm(ArithmeticFusedPathDeclarationProductRanks.incl rs)
 (ArithmeticFusedPathDeclarationProductRanks.qsize rs)(ArithmeticFusedPathDeclarationProductRanks.paid rs)oper).
 - eapply and_left;eapply and_left;do 2 eapply and_right;exact src.
 - eapply and_left;eapply and_left;do 3 eapply and_right;exact src.
 - field src.
 - field src.
 - intros J g grade m formed.
   pose(ww:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m w).
   pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs);rewrite at_model_rename in rs1.
   pose proof(m _ place)as pl;rewrite ArithmeticFusedBinderLexicalScene.scene_ren,at_model_rename in pl.
   pose proof(m _ oper)as op;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,at_model_rename in op.
   pose proof(m _ tables)as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite ArithmeticTermTowerBounds.iterate_rename in tb.
   pose proof(m _ root)as rt;cbn[rename_formula]in rt;rewrite ArithmeticProjectedNormalSweeps.source_ren in rt.
   eapply(ArithmeticFusedBinderCapturedHistory.run J _ (moved g mid)(rn g len)(rn g v)(act g pass)_ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(pi(rn g U)(rn g B))grade _ ww
   ltac:(lift m fund ArithmeticSourceStageConstruction.funded_rename)rs1 pl rt tb op formed).
   pose(next:=carry _ _ _ _ _ _ _ _ _ _ _ _ _ m go);rewrite ArithmeticBinaryConstructors.binary_rename in next;exact next.
Qed.
End ArithmeticFusedBinderProductHistory.
Print Assumptions ArithmeticFusedBinderProductHistory.application.
