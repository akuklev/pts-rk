(** The product returned by the marked physical classifier has the two
    sorts of the original enclosing application. Use the signed inner
    application for the dependent read and the outer stamp for typing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticRankedLookupInterfaces
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticFusedMarkedCountedProduct ArithmeticFusedResidentChildren ArithmeticFusedResidentStamp
 ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationSquare ArithmeticFusedPricedInterchange ArithmeticFusedCalleeReadNormal ArithmeticCapturedBinderRows
 ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticTypingRowDescent
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticFactTransport ArithmeticGuardedReturnOccurrence.
Module ArithmeticFusedMarkedProductGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation wide v:=(iterate 2471 v).
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation stamp:=ArithmeticFusedResidentStamp.row.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation place:=ArithmeticFusedOperandScene.scene.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Opaque iterate.

Theorem at_square G label K F T R v r j n k C D u f y t X U V ca av cb bv tr hc ha o W S0 ar br ur total na nb dh dk after d a b
 (Q:=ArithmeticSelectedStampWitness.obs label)(M:=dst F T R)
 (rs:res G Q K M F T R(wide v)v r)(prev:derives G(stamp Q M F v r j))(site:derives G(place Q F v r n k C D u))
 (fit:derives G(Le j(low Q)))(outer:derives G(mix Q M j(Succ n)C(app f y)t X U V ca av cb bv tr hc ha))
 (inner:derives G(ArithmeticOriginalApplicationOccurrences.origin label(Succ n)C f y(pi U V)o))
 (square:derives G(ArithmeticFusedPathDeclarationSquare.diagram W S0 n k u y(o 1)(o 6)ar br ur total))
 (left:derives G(read K n ar dh na))(right:derives G(read K(Succ n)br dk nb))
 (raw:derives G(fact(syntax_table M)(Succ(syntax_bound M))Substitute[Zero;na;nb;after]))
 (paid:derives G(read M n after d(pi a b)))(ub:derives G(Le u v))(zb:derives G(Le(pi a b)(iterate 652 v)))
 (cost:derives G(Le after(iterate 1451 v)))(script:derives G(Le d(iterate 1451 v))):
 derives G(grades M n D a b ca av cb bv).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs)).
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs). pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid rs).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs)).
 pose(typ:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ outer))).
 pose(nd:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typ)qb)).
 pose(cap:=fun height (le:height<=3413)=>transitive G _ _ _ (height_monotone height 3413 le G v)(and_left _ _ _ room)).
 pose(capn:=fun height (le:height<=3413)=>transitive G _ _ _ (height_monotone height 3413 le G v)(and_right _ _ _ room)).
 pose(bds:=ArithmeticFusedPathDeclarationProductRanks.ksize rs).
 eapply(ArithmeticFusedMarkedCountedProduct.at_square G Q K M label v n k u C f y U V o W S0 ar br ur total na nb dh dk after d(pi a b)_
 mq(ArithmeticFusedPathDeclarationProductRanks.compact rs)mm mq(ArithmeticGuardedReturnOccurrence.same_model _ _ mq)
 (and_intro _ _ _ typ(and_left _ _ _ (and_left _ _ _ inner)))inner square left right raw paid).
 - unfold ArithmeticFusedPricedInterchange.budget;repeat apply and_intro;
   first[exact(and_left _ _ _ bds)|exact(and_right _ _ _ bds)|exact(transitive _ _ _ _ nd(increasing 1451 G v))|exact cost|exact script|
   exact(transitive _ _ _ _ zb(height_monotone 652 1451 ltac:(lia)G v))].
 - exact qb. - exact ub. - apply cap;lia. - apply capn;lia.
 - intros J g l ra rb h da db A B move phys price eq _ children sh rl rr0;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
   rewrite ArithmeticBinaryConstructors.binary_rename in eq.
   pose(pair:=ArithmeticPairDeductions.second _ _ _ _ _ eq).
   pose(ea:=ArithmeticPairDeductions.first _ _ _ _ _ pair). pose(eb:=ArithmeticPairDeductions.second _ _ _ _ _ pair).
   pose proof(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ move rs)as later.
   change(rn g(wide v))with(rn g(iterate 2471 v))in later;rewrite iterate_rename in later.
   pose proof(move _ outer)as ctx;rewrite ArithmeticFusedPathDeclarationApplicationSource.mixture_ren,ArithmeticBinaryConstructors.binary_rename in ctx.
   pose proof(move _ zb)as value;cbn[rename_formula]in value;rewrite ArithmeticBinaryConstructors.binary_rename,iterate_rename in value.
   eapply(ArithmeticFusedResidentChildren.application J(rename_parameters g Q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g v)(rr g r)
   (rn g j)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(app(rn g f)(rn g y))(rn g t)(rn g X)(rn g U)(rn g V)
   (rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g tr)(rn g hc)(rn g ha)l ra rb da db(rn g a)(rn g b)later
   ltac:(lift move prev ArithmeticFusedResidentStamp.row_ren)ltac:(lift move site ArithmeticFusedOperandScene.scene_ren)(move _ fit)ctx).
   + exact(transitive _ _ _ _ (move _ ub)(increasing 1150 J(rn g v))).
   + exact value.
   + exact(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ children))price).
   + exact(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (and_right _ _ _ children))price).
   + exact sh.
   + apply and_intro;[exact(and_left _ _ _ rl)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ rl)]];
       repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;exact ea].
   + apply and_intro;[exact(and_left _ _ _ rr0)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ rr0)]];
       repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;exact eb].
Qed.
End ArithmeticFusedMarkedProductGrades.
Print Assumptions ArithmeticFusedMarkedProductGrades.at_square.
