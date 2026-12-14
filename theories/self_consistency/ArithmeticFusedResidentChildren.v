(** Apply the bounded predecessor at the two original sort occurrences.
    Their read scripts and endpoint bounds are inherited from the parent;
    the declaration is stored before entering the codomain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTermTowerBounds ArithmeticFusedResidentStamp
 ArithmeticFusedResidentScene ArithmeticFusedCalleeReadNormal ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductSource ArithmeticCapturedBinderRows ArithmeticRankedLookupInterfaces
 ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticRankStampNodes
 ArithmeticTypingRowDescent ArithmeticTypedSourceProductTyping ArithmeticDevelopedClassifierNormal ArithmeticTypedEnvironmentSyntax.
Module ArithmeticFusedResidentChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation stamp:=ArithmeticFusedResidentStamp.row.
Local Abbreviation wide v:=(iterate 2471 v). Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort). Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Opaque iterate.

Theorem both G Q K F T R v r j n k C D u U V ca av cb bv l ra rb dh dk a b (M:=dst F T R)
 (rs:res G Q K M F T R(wide v)v r)(prev:derives G(stamp Q M F v r j))(site:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (ou:derives G(obs Q M j(Succ n)C U(srt ca)))(ov:derives G(obs Q M j(Succ(Succ n))(xt C U)V(srt cb)))
 (ac:derives G(num Q ca av))(bc:derives G(num Q cb bv))(ub:derives G(Le u(iterate 1150 v)))
 (value:derives G(Le(pi a b)(iterate 652 v)))(ha:derives G(Le dh(iterate 2352 v)))(hb:derives G(Le dk(iterate 2352 v)))
 (sh:derives G(fact(syntax_table M)(Succ(syntax_bound M))Shift[Zero;u;l]))
 (left:derives G(row M n k u U ra dh a))(right:derives G(row M(Succ n)(Succ k)l V rb dk b)):
 derives G(grades M n D a b ca av cb bv).
Proof.
 pose(au:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G TPi a b))value).
 pose(bu:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.second_bound G TPi a b))value).
 pose(inc:=ArithmeticFusedPathDeclarationProductRanks.incl rs). pose(m:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs)). pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid rs).
 pose(src:=and_left _ _ _ (and_left _ _ _ ou)). pose(tgt:=and_left _ _ _ (and_left _ _ _ ov)).
 pose(da:=ArithmeticFusedResidentStamp.sorted_at G Q K F T R(wide v)v r j n k C D u U ca ra dh a rs prev
  (and_intro _ _ _ site(and_intro _ _ _ fit(and_intro _ _ _ ou(and_intro _ _ _ left(and_intro _ _ _ ha au)))))).
 pose(dom:=and_intro _ _ _ da(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc ac)).
 pose(nd:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 src)qb)).
 assert(nf:derives G(ArithmeticHereditaryNormalSyntax.normal M n a)).
 {eapply(ArithmeticFusedCalleeReadNormal.from_read G M M(iterate 652 v)n ra dh a m m);[rewrite <-iterate_add;eapply transitive with(t:=iterate 3413 v);[apply height_monotone;lia|exact(and_left _ _ _ room)]|
 rewrite <-iterate_add;eapply transitive with(t:=iterate 3413 v);[apply height_monotone;lia|exact(and_right _ _ _ room)]|exact(transitive _ _ _ _ nd(increasing 652 G v))|exact au|exact(and_right _ _ _ left)]. }
 pose(ctx:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 tgt)(transitive _ _ _ _ qb(increasing 1150 G v))).
 pose(next:=ArithmeticFusedResidentScene.extend G Q K M F T R v r n k C D u U a ra dh l (srt ca)ca av rs site ctx src left sh ub
   (transitive _ _ _ _ au(height_monotone 652 1150 ltac:(lia)G v))ha nf dom).
 apply and_intro;[exact dom|apply and_intro;[|exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc bc)]].
 exact(ArithmeticFusedResidentStamp.sorted_at G Q K F T R(wide v)v r j(Succ n)(Succ k)(xt C U)(xt D a)l V cb rb dk b rs prev
  (and_intro _ _ _ next(and_intro _ _ _ fit(and_intro _ _ _ ov(and_intro _ _ _ right(and_intro _ _ _ hb bu)))))).
Qed.
Theorem application G Q K F T R v r j n k C D u f t X U V ca av cb bv tr hc ha l ra rb dh dk a b (M:=dst F T R)
 (rs:res G Q K M F T R(wide v)v r)(prev:derives G(stamp Q M F v r j))(site:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (outer:derives G(mix Q M j(Succ n)C f t X U V ca av cb bv tr hc ha))(ub:derives G(Le u(iterate 1150 v)))
 (value:derives G(Le(pi a b)(iterate 652 v)))(pa:derives G(Le dh(iterate 2352 v)))(pb:derives G(Le dk(iterate 2352 v)))
 (sh:derives G(fact(syntax_table M)(Succ(syntax_bound M))Shift[Zero;u;l]))
 (left:derives G(row M n k u U ra dh a))(right:derives G(row M(Succ n)(Succ k)l V rb dk b)):derives G(grades M n D a b ca av cb bv).
Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 pose(prod:=ArithmeticDevelopedClassifierNormal.fixed _ _ _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs))mm
  (ArithmeticFusedPathDeclarationProductRanks.qsize rs)(ArithmeticFusedPathDeclarationProductRanks.paid rs)(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ outer)))).
 pose(norm:=ArithmeticTypedSourceProductTyping.normal_children G M(Succ n)U V mm prod).
 eapply(both G Q K F T R v r j n k C D u U V ca av cb bv l ra rb dh dk a b rs prev site fit);
 first[exact ub|exact value|exact pa|exact pb|exact sh|exact left|exact right|field outer|
 apply ArithmeticFusedPathDeclarationApplicationSource.together;[field outer|first[exact(and_left _ _ _ norm)|exact(and_right _ _ _ norm)]]].
Qed.
End ArithmeticFusedResidentChildren.
Print Assumptions ArithmeticFusedResidentChildren.both.
Print Assumptions ArithmeticFusedResidentChildren.application.
