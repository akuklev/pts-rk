(** Use the original predecessor at a compound operand, or the checked
    product-tree induction for an application-free operand. Both consume
    the same physical digit and give its original sort in the destination. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSortedOperand ArithmeticFusedPathDeclarationProductClock ArithmeticFusedPathDeclarationProductSite ArithmeticFusedPathDeclarationProductTrees
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationTreeApplication ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSpineImages ArithmeticProjectedRawInput
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedCompactVariableOrigin ArithmeticHereditaryNormalSyntax
 ArithmeticParallelPassObservation ArithmeticFusedMarkedOperandHistory ArithmeticNeutralTraceReadback ArithmeticCapturedBinderRows ArithmeticSourceModelWitnesses
 ArithmeticBinderSkeletonCertified ArithmeticBinderSkeletonGrammar ArithmeticTypedSourcePackets ArithmeticFactTransport ArithmeticSortedHeadExclusion ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypingRowDescent ArithmeticTypingOffsetParameters.
Module ArithmeticFusedSortedOperandTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation srt:=(unary TSort). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation inert t:=(Not(ArithmeticTypedEnvironmentSyntax.lambda t)).
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation ceiling:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation dep:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation raw Q k u a x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;a;x]).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation row:=ArithmeticFusedPathDeclarationProductClock.row. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation state:=ArithmeticFusedPathDeclarationProductSite.state. Local Abbreviation result:=ArithmeticFusedPathDeclarationProductSite.result.
Local Abbreviation slots:=ArithmeticFusedPathDeclarationProductSite.slots.

Lemma at_tree G Q K N F T R budget v r s (resources:sup G Q K N F T R budget v r)
 (st:derives G(state Q K N F v r s))(tree:derives G(pure(normal_bound Q)(s 5))):derives G(result F s).
Proof.
 eapply(ArithmeticFusedPathDeclarationTreeApplication.choose G(normal_bound Q)(s 5)(s 5)_ tree tree).
 intros J f X m grammar kept _;rewrite ArithmeticFusedPathDeclarationProductSite.result_ren.
 eapply(ArithmeticFusedPathDeclarationProductTrees.subtree _ _ _ _ _ _ _ _ _ _ X(rr f s)
  (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m resources)grammar);[lift m st ArithmeticFusedPathDeclarationProductSite.state_ren|exact kept].
Qed.

Lemma sorted_inert G M n D y c (mm:derives G(conditions M))(actual:derives G(ty M n D y(srt c))):derives G(inert y).
Proof.
 apply imp_intro. match goal with |-derives (?L::?H) _=>pose(h:=here H L)end.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact h].
 unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?H::?K0) _=>pose(J:=H::K0);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 (ArithmeticTypedEnvironmentSyntax.lambda y::G) y H)end.
 pose(f:=fun i=>2+i).
 pose proof(m _ (under _ _ _ actual))as t;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in t.
 eapply(ArithmeticSortedHeadExclusion.lambda J(rename_parameters f M)(rn f n)(rn f D)(Var 1)(Var 0)(rn f c)).
 - pose proof(m _ (under _ _ _ mm))as mm1;rewrite conditions_rename in mm1;exact mm1.
 - eapply ArithmeticFactTransport.transport;[|exact t];repeat first[split|exact tt|apply eq_reflexivity|apply here].
Qed.

Theorem proper G Q K N Y F T R budget v r n k C D u V a c x pass last len L i y j
 (resources:sup G Q K N F T R budget v r)(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (window:derives G(win(ceiling v)C D))(depth:derives G(dep(r 0)k n))(pt:derives G(point Q F r n k C D u V))
 (fit:derives G(Le j(low Q)))(old:derives G(obs Q N j(Succ n)C a(srt c)))(sub:derives G(raw Q k u a x))
 (my:derives G(conditions Y))(fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf Y n y))
 (start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))
 (source:(derives G(row Q K N F v r j)+derives G(pure(normal_bound Q)a))%type):
 derives G(And(typed(dst F T R)n D y(srt c))(inert y)).
Proof.
 eapply(ArithmeticFusedSortedOperand.at_digit G Q K N Y F T R budget v r n k C D u V a c x pass last len L i y j _
 resources bs bn window depth pt fit old sub my fp at0 normal start charge).
 intros J f h m site.
 pose(b:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m resources).
 pose(S0:=slots(rn f j)(rn f n)(rn f C)(rn f k)(rn f u)(rn f a)(rn f c)(rn f x)h(rn f y)(rn f D)(rn f V)).
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready b))).
 assert(t:derives J(result(ArithmeticTypingOffsetParameters.rename_parameters f F)S0)).
 {destruct source as [ih|tree].
  - eapply(ArithmeticFusedPathDeclarationProductClock.use _ _ _ _ _ _ _ (rn f j)S0 ltac:(lift m ih ArithmeticFusedPathDeclarationProductClock.row_ren)
    (eq_reflexivity _ _)(ArithmeticFusedPathDeclarationProductRanks.qsize b)(ArithmeticFusedPathDeclarationProductRanks.ksize b)site).
  - exact(at_tree _ _ _ _ _ _ _ _ _ _ S0 b site ltac:(lift m tree ArithmeticBinderSkeletonCertified.pure_rename)). }
 pose(rd:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ site)))).
 cbn[rename_formula Not];rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename.
 apply and_intro;[apply and_intro;[exact t|]|exact(sorted_inert _ _ _ _ _ _ mm t)].
 eapply(ArithmeticFusedPathDeclarationSortRanks.normal _ _ _ (rn f v) (rn f n)(rn f k)(rn f u)(rn f a)(rn f x)h(rn f y)
 (ArithmeticFusedPathDeclarationProductRanks.compact b)mm(ArithmeticFusedPathDeclarationProductRanks.ksize b)(ArithmeticFusedPathDeclarationProductRanks.paid b)rd).
Qed.
End ArithmeticFusedSortedOperandTyping.
Print Assumptions ArithmeticFusedSortedOperandTyping.proper.
