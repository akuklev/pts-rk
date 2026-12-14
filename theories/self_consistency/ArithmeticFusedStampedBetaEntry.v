(** The original stamped application determines its literal lower call.
    Normalize the two children of the firing in the compact checker and
    retain the callee body's identity when opening its bounded row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTermTowerBounds
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicVariableDepth
 ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypingRowDescent
 ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticFusedCopiedCalleeSource ArithmeticFusedCopiedSourceSquare ArithmeticFusedCopiedBetaFactors
 ArithmeticFusedCalleeReceipt ArithmeticCapturedInnerReadCases ArithmeticTypedSourceTransfer ArithmeticSourceSubstitutionReadbackPrice.
Module ArithmeticFusedStampedBetaEntry.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields.
Local Abbreviation pi:=(binary TPi). Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation priced:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Abbreviation answer:=ArithmeticFusedCopiedBetaFactors.answer. Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let l:=constr:(and_right _ _ _ h)in field l].
Local Opaque iterate.

Lemma classifier G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b ar ah an xp dp P l z d A
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(geo:derives G(scene Q F v r n k C D u))
 (original:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))(ra:derives G(row K n k u a ar ah an))
 (kids:derives G(fields K false n k u U V xp dp P l))(cls:derives G(row K n k u X z d A)):derives G(priced M(iterate 3054 v)n an(l 6)A).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)). pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res). pose(small:=ArithmeticFusedPathDeclarationProductRanks.ksize res).
 pose(qsize:=ArithmeticFusedPathDeclarationProductRanks.qsize res). pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid res).
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ geo))).
 pose(ev:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ geo))).
 assert(cod:derives G(row K(Succ n)(Succ k)(l 0)V(l 2)(l 4)(l 6)))by field kids.
 eapply(ArithmeticFusedSymbolicOffsetEvidence.open0 G Q F r n k C D u _ ev);intros J e A0 m pt.
 rewrite ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename.
 pose proof(m _ small)as sz;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in sz.
 pose proof(m _ original)as src;rewrite ArithmeticFusedPathDeclarationApplicationSource.mixture_ren in src.
 pose proof(m _ kids)as p;rewrite ArithmeticCapturedPairedBinders.fields_ren in p.
 eapply(ArithmeticFusedCopiedSourceSquare.at_source J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e M)(rn e v)(rn e n)(rn e k)(rn e u)(rn e a)(rn e V)(rn e s)(rn e ar)(rn e(l 2))(rn e(l 0))(rn e hs)(rn e X)(rn e z)(rn e d)(rn e A)(rn e an)(rn e ah)(rn e(l 6))(rn e(l 4))(rn e C)(rn e U)(rn e cb));
 [lift m mq conditions_rename|lift m mk conditions_rename|lift m mm conditions_rename|lift m qsize ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|exact sz|
 lift m room ArithmeticFusedPathDeclarationSquarePrice.radius_ren|exact(m _ cut)|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))|
 exact(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ src))))|exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ src)))))|
 field src|field src|field p|lift m ra ArithmeticCapturedBinderRows.row_ren|lift m cod ArithmeticCapturedBinderRows.row_ren|lift m cls ArithmeticCapturedBinderRows.row_ren].
Qed.
Theorem at_firing G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A script end0 w Z
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (original:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(row K n k u f fr fh fn))(ra:derives G(row K n k u a ar ah an))(product:derives G(row K n k u(pi U V)xp dp P))
 (kids:derives G(fields K false n k u U V xp dp P l))(cls:derives G(row K n k u X z d A))(edge:derives G(beta K n fr ar script end0 w))
 (go:answer G M v n D an(l 5)(l 6)end0 A ca av cb bv fn Z):derives G Z.
Proof.
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res). pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(small:=ArithmeticFusedPathDeclarationProductRanks.ksize res). pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid res).
 pose(i:=ArithmeticFusedPathDeclarationProductRanks.incl res).
 pose(formed:=ArithmeticFusedCopiedCalleeSource.at_source G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A res prev geo fit original rf ra product kids cls).
 pose(cert:=classifier G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b ar ah an xp dp P l z d A res geo original ra kids cls).
 assert(tail0:derives G(read K n(w 4)(w 1)end0))by field edge.
 pose(size:=fun l=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ l tail0)(transitive _ _ _ _ (and_right _ _ _ small)(height_monotone 1150 2352 ltac:(lia)G v))).
 eapply(ArithmeticFusedCopiedBetaFactors.at_callee G K K M v n D fr ar w script end0 an ah fn fh(l 5)(l 6)A ca av cb bv Z);
 [exact mk|exact mk|exact mm|exact small|exact room|exact edge|exact(and_right _ _ _ ra)|exact(and_right _ _ _ rf)|exact(size 2)|exact(size 3)|exact formed|
 eapply ArithmeticTypedSourceTransfer.numeric;[exact i|field original]|eapply ArithmeticTypedSourceTransfer.numeric;[exact i|field original]|exact cert|exact go].
Qed.
End ArithmeticFusedStampedBetaEntry.
Print Assumptions ArithmeticFusedStampedBetaEntry.at_firing.
