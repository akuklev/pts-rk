(** Recover the callee's grade at an application beneath any retained typing
    binder. Both original and compact observations fit the destination table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets
 ArithmeticFusedOperandScene ArithmeticFusedOperandSourcePrefix ArithmeticFusedStampedSpinePrice ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSourceGrade ArithmeticFusedPathDeclarationVariableRank
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedOperandDeclarationMaps ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation
 ArithmeticTypedSourceLeafPackets ArithmeticNormalizedProgram ArithmeticTypingContext ArithmeticRankStampNodes ArithmeticTypingRowDescent
 ArithmeticTypedProductGrades ArithmeticNeutralSpineGrade ArithmeticCapturedInnerReadCases ArithmeticJointBetaInputs ArithmeticTermTowerBounds.
Module ArithmeticFusedBinderSpinePrice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation basis:=ArithmeticFusedStampedSpinePrice.basis. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp). Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation seen:=ArithmeticCapturedInnerReadCases.result.
Local Abbreviation raw Q k u t x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;t;x]).
Local Opaque iterate.

Lemma source_basis G Q K N F T R budget v r n k C D u (M:=dst F T R)(rs:res G Q K N F T R budget v r)
 (place:derives G(scene Q F v r n k C D u)):basis G Q M N M n C k u(r 8).
Proof.
 intros J f name V m typed number.
 pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs).
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs1). pose(mq:=and_left _ _ _ cfg). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose proof(m _ place)as site;rewrite ArithmeticFusedOperandScene.scene_ren in site.
 pose(maps:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ site))).
 pose(pref:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ maps))).
 pose(form:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mq)typed).
 pose(lk:=ArithmeticFusedPathDeclarationVariableRank.lookup J(rename_parameters f Q)(rename_parameters f M)(Succ(rn f n))(rn f C)name V(rn f k)
 mq mm(ArithmeticFusedPathDeclarationProductRanks.incl rs1)typed number).
 eapply(ArithmeticFusedPathDeclarationSourceGrade.lookup J(rename_parameters f Q)(Oren f F)(rn f T)(rn f R)(rn f budget)(rr f r)(rn f n)(rn f k)(rn f C)V).
 - exact cfg.
 - exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 typed).
 - apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ site))|exact(imp_elim _ _ _ pref form)].
 - exact(and_left _ _ _ (and_right _ _ _ maps)).
 - exact lk.
Qed.

Theorem at_read G Q K N F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr ar h z kind w
 (M:=dst F T R)(rs:res G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))
 (fit:derives G(Le j(low Q)))(normal:derives G(nf N(Succ n)(app f a)))(source:derives G(mix Q N j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (fn:derives G(raw K k u f fr))(physical:derives G(seen kind K n fr ar h z w)):
 derives G(match kind with ArithmeticCapturedInnerReadCases.Neutral=>Eq Zero Zero|_=>And(ArithmeticTypedProductGrades.bounds av bv(r 8))(ArithmeticNeutralSpineGrade.priced M(r 8)(Succ n)C X)end).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mq:=and_left _ _ _ cfg). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs). pose(mn:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 pose(iq:=ArithmeticFusedPathDeclarationProductRanks.incl rs). pose(kb:=ArithmeticFusedPathDeclarationProductRanks.ksize rs).
 pose(funds:=ArithmeticFusedPathDeclarationProductRanks.paid rs).
 assert(ik:derives G(inc K M)).
 {apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mk)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mm)|apply and_intro]].
  all:eapply transitive;[first[exact(and_left _ _ _ kb)|exact(and_right _ _ _ kb)]|eapply transitive;[apply(height_monotone _ 3413);lia|field funds]]. }
 assert(nu:derives G(nf M n u)).
 {eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ place)))|].
  intros J e Y m point;rewrite ArithmeticHereditaryNormalSyntax.normal_rename;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ point))). }
 pose(all:=ArithmeticFusedStampedSpinePrice.all_rows G Q M N M n C k u(r 8)mq mm mn mm iq iq nu(source_basis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs place)).
 pose proof(all_elim G _ j all)as prev;rewrite ArithmeticFusedStampedSpinePrice.inst_row in prev.
 pose(neg:=ArithmeticJointBetaInputs.source_not_lambda _ _ _ _ _ mn normal).
 pose(original:=ArithmeticFusedStampedSpinePrice.original_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ source).
 pose(fn1:=ArithmeticTypedSourceTransfer.numeric G K M Substitute[k;u;f;fr]ik fn).
 destruct kind;[apply eq_reflexivity| |].
 all:eapply(ArithmeticNeutralSpineGrade.application G Q M(r 8)(Succ n)C f a X U V ca av cb bv tr hc ha mm iq original);
    eapply(ArithmeticFusedStampedSpinePrice.use G Q M N M n C k u(r 8)j f(pi U V)fr(w 2)(w 3)prev);apply and_intro;[exact fit|apply and_intro;[exact(and_left _ _ _ source)|apply and_intro;[exact neg|apply and_intro;[exact fn1|]]]].
 - apply or_left;field physical.
 - apply or_right;eapply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.WeakTarget _ ik);field physical.
Qed.
End ArithmeticFusedBinderSpinePrice.
Print Assumptions ArithmeticFusedBinderSpinePrice.at_read.
