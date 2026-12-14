(** Hidden application classifiers are earlier typing occurrences even
    when they are larger than the application. Use the destination as
    the fixed observer for the normality of the original classifiers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandQuery ArithmeticFusedOperandStamp ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedSymbolicOffsetRoot
 ArithmeticDevelopedClassifierNormal ArithmeticTypedSourceProductTyping ArithmeticCapturedPairedBinders ArithmeticCapturedBinderRows ArithmeticHereditaryNormalSyntax
 ArithmeticNormalizedProgram ArithmeticTypedSourceTransfer ArithmeticRankStampNodes ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning.
Module ArithmeticFusedOperandApplicationFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation readrow:=ArithmeticCapturedBinderRows.row. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Definition formed M n D U V ca av cb bv:=And(sorted M n D U ca av)(sorted M(Succ n)(xt D U)V cb bv).
Theorem components G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b xp dp P l
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))
 (geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (source:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))(kids:derives G(fields K false n k u U V xp dp P l)):
 derives G(formed M n D(l 5)(l 6)ca av cb bv).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)). pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(inc0:=ArithmeticFusedPathDeclarationProductRanks.incl res). pose(qsize:=ArithmeticFusedPathDeclarationProductRanks.qsize res).
 pose(pay:=ArithmeticFusedPathDeclarationProductRanks.paid res). pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res). pose(sz:=ArithmeticFusedPathDeclarationProductRanks.ksize res).
 pose(original:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ source))).
 pose(nP:=ArithmeticDevelopedClassifierNormal.fixed _ _ _ _ _ _ _ _ mq mm qsize pay original).
 pose(normal:=ArithmeticTypedSourceProductTyping.normal_children G M(Succ n)U V mm nP).
 pose(ou:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ source))). pose(ov:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ source)))).
 pose(du:=ArithmeticFusedPathDeclarationApplicationSource.together _ _ _ _ _ _ _ _ ou(and_left _ _ _ normal)).
 pose(dv:=ArithmeticFusedPathDeclarationApplicationSource.together _ _ _ _ _ _ _ _ ov(and_right _ _ _ normal)).
 assert(ra:derives G(readrow K n k u U(l 1)(l 3)(l 5)))by field kids.
 assert(rb:derives G(readrow K(Succ n)(Succ k)(l 0)V(l 2)(l 4)(l 6)))by field kids.
 pose(left:=ArithmeticFusedOperandStamp.sorted_at G Q K M F T R budget v r j U n k C D u ca(l 1)(l 3)(l 5)res prev geo fit du ra).
 pose(nu:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k u U(l 1)(l 3)(l 5)mk mm sz pay ra).
 assert(dom:derives G(sorted M n D(l 5)ca av))by(apply and_intro;[exact left|eapply ArithmeticTypedSourceTransfer.numeric;[exact inc0|field source]]).
 pose(ctx:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1(and_left _ _ _ ov))(transitive _ _ _ _ (and_right _ _ _ qsize)(increasing 1150 G v))).
 pose(child:=ArithmeticFusedOperandScene.extend G Q K M F T R budget v r n k C D u U(l 5)(l 1)(l 3)(l 0)(srt ca)ca av res geo ctx(and_left _ _ _ ou)ra ltac:(field kids)nu dom).
 pose(right:=ArithmeticFusedOperandStamp.sorted_at G Q K M F T R budget v r j V(Succ n)(Succ k)(xt C U)(xt D(l 5))(l 0)cb(l 2)(l 4)(l 6)res prev child fit dv rb).
 apply and_intro;[exact dom|apply and_intro;[exact right|eapply ArithmeticTypedSourceTransfer.numeric;[exact inc0|field source]]].
Qed.

Theorem classifier G Q K F T R budget v r j n k C D u f a X U V ca av cb bv s hs b z d A
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(prev:derives G(stamp Q K M F v r j))
 (geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (source:derives G(mix Q M j(Succ n)C f a X U V ca av cb bv s hs b))(rd:derives G(readrow K n k u X z d A)):
 derives G(sorted M n D A cb bv).
Proof.
 pose(old:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ source))))).
 pose(inc0:=ArithmeticFusedPathDeclarationProductRanks.incl res).
 pose(norm:=ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal _ inc0(and_right _ _ _ (and_left _ _ _ old))).
 assert(start:derives G(obs Q M j(Succ n)C X(srt cb)))by(apply and_intro;[apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ old))|exact norm]|exact(and_right _ _ _ old)]).
 apply and_intro;[exact(ArithmeticFusedOperandStamp.sorted_at G Q K M F T R budget v r j X n k C D u cb z d A res prev geo fit start rd)|
 eapply ArithmeticTypedSourceTransfer.numeric;[exact inc0|field source]].
Qed.
End ArithmeticFusedOperandApplicationFormation.
Print Assumptions ArithmeticFusedOperandApplicationFormation.components.
Print Assumptions ArithmeticFusedOperandApplicationFormation.classifier.
