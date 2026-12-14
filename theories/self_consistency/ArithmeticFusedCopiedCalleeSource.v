(** Recover normalized callee, argument, domain, codomain and classifier
    judgments from the five strict predecessors of the original application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedOperandStamp ArithmeticFusedOperandScene
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypingRowDescent
 ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticFusedOperandNeutralChildren ArithmeticFusedPathDeclarationNeutralEndpoint ArithmeticNeutralLiteralEndpoint.
Module ArithmeticFusedCopiedCalleeSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation readrow:=ArithmeticCapturedBinderRows.row. Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation pi:=(binary TPi).

Theorem at_source G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))
 (geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (original:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))
 (rf:derives G(readrow K n k u f fr fh fn))(ra:derives G(readrow K n k u a ar ah an))
 (product:derives G(readrow K n k u(pi U V)xp dp P))(kids:derives G(fields K false n k u U V xp dp P l))(cls:derives G(readrow K n k u X z d A)):
 derives G(ArithmeticNeutralLiteralEndpoint.smaller M n D fn an(l 5)(l 6)A ca cb).
Proof.
 pose(ch:=ArithmeticFusedOperandNeutralChildren.at_product G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b fr fh fn ar ah an xp dp P l z d A
 res prev geo fit original rf ra product kids cls).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res). pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(size:=ArithmeticFusedPathDeclarationProductRanks.ksize res). pose(paid:=ArithmeticFusedPathDeclarationProductRanks.paid res).
 assert(dom:derives G(readrow K n k u U(l 1)(l 3)(l 5)))by field kids.
 assert(cod:derives G(readrow K(Succ n)(Succ k)(l 0)V(l 2)(l 4)(l 6)))by field kids.
 pose(nf0:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v).
 unfold ArithmeticNeutralLiteralEndpoint.smaller.
 repeat first[solve[field ch]|solve[eapply nf0;[exact mk|exact mm|exact size|exact paid|first[exact rf|exact ra|exact dom|exact cod|exact cls]]]|apply and_intro].
Qed.
End ArithmeticFusedCopiedCalleeSource.
Print Assumptions ArithmeticFusedCopiedCalleeSource.at_source.
