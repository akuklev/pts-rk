(** Construct both child reads from the same original typing predecessor.
    Reconstruct the shift and the numeral of the annotation internally. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeClock
 ArithmeticDevelopedTypingClockOffset ArithmeticDevelopedTypingReadClock ArithmeticDevelopedCompactPackage ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticWorkerBodyLabelledLambda
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticTypingRowDescent
 ArithmeticDevelopedReadTreeBinder ArithmeticDevelopedReadTreeShift ArithmeticDevelopedBinderDomainNumber ArithmeticReadbackSortGrade ArithmeticDomainSyntax
 ArithmeticRankStampNodes ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetRoot ArithmeticSourceModelWitnesses
 ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticCallBounds ArithmeticArgumentPruning.
Module ArithmeticDevelopedBinderPredecessor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rec:=ArithmeticDevelopedReadTreeNodes.record. Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result.
Local Abbreviation cash:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base.
Local Abbreviation raw K u ur:=(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]).
Local Abbreviation opn:=ArithmeticCapturedBinderRead.node. Local Abbreviation binder:=ArithmeticCapturedBinderRead.binder.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap. Local Abbreviation tick:=ArithmeticDevelopedReadTreeClock.line.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation sort:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Opaque iterate.
Record premises G lam Q K F T R budget v r j n k E D u a b ca B:=Premises {
 resources:sup G Q K(dst F T R)F T R budget v r; funded:derives G(cash v K);
 typings:derives G(stamp Q K(dst F T R)F v r(low Q)); previous:derives G(tick Q K(dst F T R)F v r(cap Q)j);
 position:derives G(scene Q F v r n k E D u); index_bound:derives G(Le j(low Q));
 root:derives G(ty Q(r 0)(r 1)(r 2)(r 3)); term_bound:derives G(Le(binder lam a b)(normal_bound Q));
 domain:derives G(obs Q(dst F T R)j(Succ n)E a(sort ca)); body:derives G(obs Q(dst F T R)j(Succ(Succ n))(xt E a)b B)
}.
Lemma later {G lam Q K F T R budget v r j n k E D u a b ca B}
 (ctx:premises G lam Q K F T R budget v r j n k E D u a b ca B){J f}(more:mv G J f):
 premises J lam(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f a)(rn f b)(rn f ca)(rn f B).
Proof.
 destruct ctx as [res paid clock prev site fit seed size dom bod];constructor.
 - exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 - lift more paid ArithmeticDevelopedCompactPackage.funded_ren.
 - lift more clock ArithmeticFusedOperandStamp.row_ren.
 - pose proof(more _ prev)as h;rewrite ArithmeticDevelopedReadTreeClock.line_ren,ArithmeticDevelopedTypingClockOffset.cap_ren in h;exact h.
 - lift more site ArithmeticFusedOperandScene.scene_ren.
 - exact(more _ fit).
 - lift more seed ArithmeticTypedEnvironmentSyntax.typing_rename.
 - pose proof(more _ size)as h;unfold binder in h;cbn[rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - pose proof(more _ dom)as h;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - pose proof(more _ bod)as h;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h.
Qed.
Local Ltac goal_ren:=unfold binder;rewrite ArithmeticDevelopedReadTreeWitness.result_ren,ArithmeticBinaryConstructors.binary_rename.
Section Site.
Context {G lam Q K F T R budget v r j n k E D u a b ca B}
 (ctx:premises G lam Q K F T R budget v r j n k E D u a b ca B).
Lemma at_shift ur av (sh:derives G(raw K u ur))(number:derives G(ArithmeticTypedSourcePackets.nat_value(dst F T R)ca av)):
 derives G(result true K v n k u(binder lam a b)).
Proof.
 pose(copy:=ctx);destruct copy as [res paid clock prev site fit seed size dom bod].
 pose(input:=ArithmeticDevelopedTypingClockOffset.at_scene _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res site seed(and_left _ _ _ (and_left _ _ _ dom))).
 pose(buy:=ArithmeticDevelopedReadTreeClock.use G Q K(dst F T R)F v r(cap Q)j n k E D u a(sort ca)prev(and_intro _ _ _ site(and_intro _ _ _ input(and_intro _ _ _ fit dom)))).
 eapply(ArithmeticDevelopedReadTreeWitness.use _ _ _ _ _ _ _ _ _ buy);intros J f ar da x more left;goal_ren.
 destruct(later ctx more)as [rs money funded_clock previous1 place jfit root1 bound1 domain1 body1].
 eapply(ArithmeticDevelopedReadTreeBinder.at_left J lam(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f ur)(rn f a)(rn f b)(rn f ca)(rn f av)(rn f B)ar da x
   rs money funded_clock previous1 place jfit root1 bound1 domain1 body1).
 - unfold ArithmeticTypedSourcePackets.nat_value in number;lift more number fact_rename.
 - lift more sh fact_rename.
 - exact left.
Qed.
End Site.
Section Number.
Context {G lam Q K F T R budget v r j n k E D u a b ca B}
 (ctx:premises G lam Q K F T R budget v r j n k E D u a b ca B).
Lemma at_number av (number:derives G(ArithmeticTypedSourcePackets.nat_value(dst F T R)ca av)):
 derives G(result true K v n k u(binder lam a b)).
Proof.
 pose(copy:=ctx);destruct copy as [res paid clock prev site fit seed size dom bod].
 pose(typed:=and_left _ _ _ (and_left _ _ _ dom)).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed)).
 pose(input:=ArithmeticDevelopedTypingClockOffset.at_scene _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res site seed typed).
 eapply(ArithmeticDevelopedReadTreeShift.observe G Q K F T R budget v r n k E D u _ res paid site nn input);intros J f ur more sh;goal_ren.
 eapply(at_shift (later ctx more)ur(rn f av)sh);unfold ArithmeticTypedSourcePackets.nat_value in number;lift more number fact_rename.
Qed.
End Number.
Section Final.
Context {G lam Q K F T R budget v r j n k E D u a b ca B}
 (ctx:premises G lam Q K F T R budget v r j n k E D u a b ca B).
Theorem children:derives G(result true K v n k u(binder lam a b)).
Proof.
 pose(copy:=ctx);destruct copy as [res paid clock prev site fit seed size dom bod].
 pose(typed:=and_left _ _ _ (and_left _ _ _ dom)).
 eapply ex_elim;[exact(ArithmeticDevelopedBinderDomainNumber.at_domain _ _ _ _ _ _ _ _ _ _ _ _ _ _ res typed)|].
 match goal with |-derives (?H::?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G H);pose(num:=and_right _ _ _ (here L H))end.
 unfold shift_formula;goal_ren;eapply(at_number (later ctx m)(Var 0));exact num.
Qed.
End Final.
End ArithmeticDevelopedBinderPredecessor.
Print Assumptions ArithmeticDevelopedBinderPredecessor.children.
