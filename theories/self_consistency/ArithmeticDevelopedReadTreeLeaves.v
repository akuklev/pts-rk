(** Original variables and sorts at every typing step. The same bound
    covers arbitrary normal syntax when the replacement is not a lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicVariableDepth ArithmeticDevelopedTypingReadClock ArithmeticFusedBinderClassifierRows ArithmeticBinderSkeletonCertified
 ArithmeticDevelopedCompactPackage ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticTypingRowDescent
 ArithmeticFusedOperandScene ArithmeticBinderSkeletonGrammar ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeFixed ArithmeticDevelopedNeutralRows ArithmeticDevelopedTypingClockOffset ArithmeticSourceModelWitnesses
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint.
Module ArithmeticDevelopedReadTreeLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation input:=ArithmeticDevelopedTypingReadClock.inputs.
Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result.
Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap. Local Abbreviation it:=iterate. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation leaf:=ArithmeticBinderSkeletonGrammar.leaf_tag. Local Opaque iterate.
Section AtInput.
Context G Q K F T R b v r j n k E D u t A (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(fund:derives G(paid v K))(state:derives G(input Q M F v r(cap Q)j n k E D u t A)).
Theorem fixed (class:(derives G(pure(normal_bound Q)t)+derives G(Not(lam u)))%type):derives G(result true K v n k u t).
Proof.
 pose(site:=and_left _ _ _ state).
 pose(seen:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state))).
 pose(typed:=and_left _ _ _ (and_left _ _ _ seen));pose(normal:=and_right _ _ _ (and_left _ _ _ seen)).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(size:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed)).
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 assert(replacement:derives G(nf M n u)).
 { eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ site)))|].
   intros J f B move pt;rewrite ArithmeticHereditaryNormalSyntax.normal_rename;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt))). }
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ site))).
 pose(w:=it 21 v).
 assert(nsize:derives G(Le n w))by(eapply transitive;[exact(transitive _ _ _ _ nn qb)|apply increasing]).
 assert(tsize:derives G(Le t w))by(eapply transitive;[exact(transitive _ _ _ _ size qb)|apply increasing]).
 assert(usize:derives G(Le u w))by(eapply transitive;[exact(and_left _ _ _ (and_right _ _ _ state))|apply monotone;exact qb]).
 eapply(ArithmeticDevelopedReadTreeFixed.allocate G K v _ (ArithmeticFusedPathDeclarationProductRanks.compact res)fund).
 intros J f P m mp incl bound sy nr;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
 pose(Z:=rm f M). pose(wf:=it 21(rn f v)).
 assert(buy:ArithmeticDevelopedNeutralRows.output J P(rn f n)(rn f k)(rn f u)(rn f t)(result true(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f t))).
 { intros L g y d more row;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
   eapply(ArithmeticDevelopedReadTreeFixed.transfer L(rm g P)_ _ _ _ _ _ y d);[lift more incl ArithmeticTypedSourceTransfer.includes_rename| |exact row].
   pose proof(more _ bound)as h;cbn[rename_formula]in h;rewrite iterate_rename in h;exact h. }
 assert(zm:derives J(conditions Z))by(lift m mm conditions_rename).
 assert(zu:derives J(nf Z(rn f n)(rn f u)))by(lift m replacement ArithmeticHereditaryNormalSyntax.normal_rename).
 assert(zt:derives J(nf Z(Succ(rn f n))(rn f t)))by(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename).
 assert(ww:rn f w=wf)by apply iterate_rename.
 pose proof(m _ nsize)as ns;pose proof(m _ usize)as us;pose proof(m _ tsize)as ts;cbn[rename_formula]in ns,us,ts;rewrite ww in ns,us,ts.
 destruct class as [grammar|nonlambda].
 - eapply(ArithmeticFusedBinderClassifierRows.fixed J P Z Z(rn f(normal_bound Q))wf(rn f n)(rn f k)(rn f u)(rn f t)_ mp zm zm zu zt(m _ size)ltac:(lift m grammar ArithmeticBinderSkeletonCertified.pure_rename)(m _ cut)ns us ts sy nr buy).
 - eapply(ArithmeticDevelopedNeutralRows.fixed J P Z Z wf(rn f n)(rn f k)(rn f u)(rn f t)_ mp zm zm zu zt ltac:(pose proof(m _ nonlambda)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no;exact no)(m _ cut)ns us ts sy nr buy).
Qed.
End AtInput.
Theorem at_leaf G Q K F T R b v r j n k E D u tag a A (M:=dst F T R)(t:=unary(leaf tag)a)
 (res:sup G Q K M F T R b v r)(fund:derives G(paid v K))(state:derives G(input Q M F v r(cap Q)j n k E D u t A)):
 derives G(result true K v n k u t).
Proof.
 apply(fixed G Q K F T R b v r j n k E D u t A res fund state);left;apply ArithmeticBinderSkeletonCertified.leaf.
 pose(seen:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state))).
 eapply transitive;[exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2(and_left _ _ _ (and_left _ _ _ seen)))|].
 apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound.
Qed.
End ArithmeticDevelopedReadTreeLeaves.
Print Assumptions ArithmeticDevelopedReadTreeLeaves.fixed.
Print Assumptions ArithmeticDevelopedReadTreeLeaves.at_leaf.
