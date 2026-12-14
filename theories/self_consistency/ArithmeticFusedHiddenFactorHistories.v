(** Both named factors of the original dependent interchange start in
    the source rule's 384-row window. The shifted replacement is bounded
    by the square of its value, independently of the interchange table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticSourceLocations ArithmeticFusedHiddenSweepWindow ArithmeticFusedHiddenRawHistory
 ArithmeticProjectedRawInput ArithmeticFusedPathDeclarationSquare ArithmeticFusedPathDeclarationRawPrice ArithmeticFusedPathDeclarationSquareRows ArithmeticSubstitutionCrossModel ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassExistence ArithmeticParallelPassObservation
 ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticPolynomialShiftSyntax ArithmeticPairSquaring ArithmeticAdditionOrder ArithmeticHereditaryNormalSetup
 ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroBinderPrice ArithmeticTypedModelSyntax ArithmeticNeutralSquareHeights ArithmeticRankStampNodes ArithmeticTypingOffsetParameters ArithmeticNormalizedApplicationOrigin ArithmeticFusedSymbolicVariableDepth.
Module ArithmeticFusedHiddenFactorHistories.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source. Local Abbreviation hist:=ArithmeticFusedHiddenSweepWindow.history.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation scoped:=ArithmeticParallelPassData.scope.
Local Abbreviation diagram:=ArithmeticFusedPathDeclarationSquare.diagram. Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation site:=ArithmeticFusedOperandScene.scene. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Opaque iterate.
Definition input v q w n x:=And(scoped v q n x)(Le(Add n x)(iterate 384 w)).
Lemma input_ren v q w n x f:rename_formula f(input v q w n x)=input(rn f v)(rr f q)(rn f w)(rn f n)(rn f x).
Proof. unfold input;cbn[rename_formula rename_term];rewrite ArithmeticParallelPassData.scope_rename,iterate_rename;reflexivity. Qed.

Lemma named G e mid stop grade v q W R n k u t x (w:=digit mid)(window:win G e mid stop grade v q)
 (mw:derives G(model W R(Succ W)))(op:derives G(row W R Substitute[k;u;t;x]))(cut:derives G(Le k n))(su:sc G n u)(st:sc G(Succ n)t)
 (nn:derives G(Le n(iterate 82 w)))(uu:derives G(Le u(iterate 82 w)))(tt:derives G(Le t(iterate 82 w))):derives G(input v q w n x).
Proof.
 eapply(ArithmeticProjectedRawInput.observe G(iterate 82 w)n k u t _ su st cut nn uu tt);intros J f y m cert;rewrite input_ren.
 rewrite iterate_rename in cert.
 pose(eq0:=ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ _ _ _ _ _ (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ cert)
   ltac:(lift m mw model_rename)(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ cert)ltac:(lift m op fact_rename)).
 destruct(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ cert)as [O [S0 [mo sy]]].
 pose proof(ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ cert)as yb;rewrite <-iterate_add in yb.
 pose proof(m _ nn)as nb;cbn[rename_formula]in nb;rewrite iterate_rename in nb.
 assert(size:derives J(Le(Add(rn f n)(rn f x))(iterate 384(rn f w)))).
 { eapply left_equality;[exact(addition_right _ _ _ (rn f n)eq0)|].
   eapply transitive;[apply(sum_bound _ _ _ (iterate 235(rn f w)));[eapply transitive;[exact nb|apply height_monotone;lia]|exact yb]|].
   rewrite <-iterate_add;apply height_monotone;lia. }
 pose proof(m _ (ArithmeticFusedHiddenRawHistory.start _ _ _ _ _ _ _ window))as pre;cbn[rename_formula]in pre;rewrite iterate_rename in pre.
 apply and_intro;[|exact size].
 eapply(ArithmeticParallelPassExistence.scoped J O S0(rn f v)(rr f q)(rn f n)(rn f x)mo
 ltac:(lift m (ArithmeticFusedHiddenSweepWindow.passes window) ArithmeticParallelPassBounds.ready_rename)(transitive _ _ _ _ size pre)).
 eapply ArithmeticFactTransport.transport;[|exact sy];repeat first[split|exact tt|apply eq_reflexivity|exact eq0].
Qed.

Lemma square G e mid stop grade v q W R n k u a B s ar br ur total (w:=digit mid)(window:win G e mid stop grade v q)
 (sq:derives G(diagram W R n k u a B s ar br ur total))
 (sn:derives G(Le(Succ n)(iterate 79 w)))(uu:derives G(Le u(iterate 79 w)))
 (aa:derives G(Le a(iterate 79 w)))(bb:derives G(Le B(iterate 79 w))):
 derives G(And(input v q w n ar)(input v q w(Succ n)br)).
Proof.
 pose(mw:=and_left _ _ _ sq). pose(cut:=and_left _ _ _ (and_right _ _ _ sq)).
 assert(su:sc G n u)by(exists W,R;split;[exact mw|field sq]).
 assert(sa:sc G(Succ n)a)by(exists W,R;split;[exact mw|field sq]).
 assert(sb:sc G(Succ(Succ n))B)by(exists W,R;split;[exact mw|field sq]).
 pose(up:=height_monotone 79 82 ltac:(lia)G w). pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ sn).
 apply and_intro.
 - exact(named G e mid stop grade v q W R n k u a ar window mw ltac:(field sq)cut su sa
    (transitive _ _ _ _ nn up)(transitive _ _ _ _ uu up)(transitive _ _ _ _ aa up)).
 - eapply(ArithmeticProjectedRawInput.fresh G(ArithmeticPolynomialShiftSyntax.capacity n u));intros J f T m mt;rewrite input_ren.
   rewrite ArithmeticPolynomialShiftSyntax.capacity_rename in mt.
   pose proof(m _ sq)as d;rewrite ArithmeticFusedPathDeclarationSquare.diagram_ren in d.
   pose(window1:=ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m window).
   pose(su1:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su).
   pose(src:=and_left _ _ _ d).
   pose(poly:=ArithmeticPolynomialShiftSyntax.capacity(rn f n)(rn f u)).
   assert(sh:ArithmeticFusedPathDeclarationSquareRows.witness J Shift[Zero;rn f u;rn f ur])by(exists(rn f W),(rn f R);split;[exact src|field d]).
   pose(info:=ArithmeticFusedPathDeclarationRawPrice.shift J poly T(rn f n)(rn f u)(rn f ur)mt su1 sh(reflexive _ _)).
   assert(sur:sc J(Succ(rn f n))(rn f ur))by(exists poly,T;split;[exact mt|exact(and_left _ _ _ (and_right _ _ _ info))]).
   pose proof(m _ uu)as u1;cbn[rename_formula]in u1;rewrite iterate_rename in u1.
   assert(size:derives J(Le(rn f ur)(iterate 82(rn f w)))).
   {eapply transitive;[exact(and_right _ _ _ (and_right _ _ _ info))|change 82 with (3+79);rewrite iterate_add;apply product_bound;exact u1]. }
   eapply(named J(rr f e)(moved f mid)(moved f stop)(rn f grade)(rn f v)(rr f q)(rn f W)(rn f R)(Succ(rn f n))(Succ(rn f k))(rn f ur)(rn f B)(rn f br)
    window1 src ltac:(field d) (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (m _ cut))sur (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb));
    first[exact size|pose proof(m _ (transitive _ _ _ _ sn up))as paid;cbn[rename_formula rename_term]in paid;rewrite iterate_rename in paid;exact paid|
    pose proof(m _ (transitive _ _ _ _ bb up))as paid;cbn[rename_formula]in paid;rewrite iterate_rename in paid;exact paid].
Qed.
Lemma sweep G e mid stop grade v q n x i (window:win G e mid stop grade v q)(ready:derives G(input v q(digit mid)n x))(rounds:derives G(Le i(Succ grade))):
 derives G(hist v q n x i).
Proof.
 eapply(ArithmeticFusedHiddenSweepWindow.run _ _ _ _ _ _ _ _ _ _ window);[|exact rounds|exact(and_right _ _ _ ready)].
 exists(ArithmeticParallelPassBounds.scopes v),(q 2);split;[field(ArithmeticFusedHiddenSweepWindow.passes window)|exact(and_left _ _ _ ready)].
Qed.
Theorem at_application G e mid stop grade v q K F T R budget r n k C D u f a A U B ca av cb bv s h l W P ar br ur total
 (Q:=at_model mid)(M:=dst F T R)(window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)
 (loc:derives G(site Q F v r n k C D u))(seed0:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))
 (old:derives G(ArithmeticNormalizedApplicationOrigin.parts Q(Succ n)C f a A U B ca av cb bv s h l))
 (sq:derives G(diagram W P n k u a B s ar br ur total)):
 derives G(And(input v q(digit mid)n ar)(input v q(digit mid)(Succ n)br)).
Proof.
 pose(arg:=and_left _ _ _ (and_right _ _ _ old)).
 pose(cod:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old)))).
 pose(funded:=and_right _ _ _ (and_right _ _ _ (ArithmeticFusedHiddenSweepWindow.stage window))).
 pose(small:=ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticTypedModelSyntax.normal_limit_subst ArithmeticNeutralSquareHeights.original_normal G(seed mid)(digit mid)funded).
 pose(upper:=transitive _ _ _ _ small(height_monotone 58 79 ltac:(lia)G(digit mid))).
 eapply(square _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ window sq);
   [exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 arg)upper)| |
    exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 arg)upper)|
    exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 cod)upper)].
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))|].
 intros J g V move pt;cbn[rename_formula];rewrite iterate_rename.
 pose(w:=ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ move window).
 pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ move rs).
 pose proof(move _ loc)as place;rewrite ArithmeticFusedOperandScene.scene_ren in place.
 eapply(ArithmeticFusedHiddenRawHistory.offset J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)(rename_parameters g K)(ArithmeticTypingOffsetParameters.rename_parameters g F)
 (rn g T)(rn g R)(rn g budget)(rr g r)(rn g n)(rn g k)(rn g C)(rn g D)(rn g u)V(rn g a)(rn g U)w rs1 (and_left _ _ _ (and_right _ _ _ place))pt);
 [lift move seed0 ArithmeticTypedEnvironmentSyntax.typing_rename|lift move arg ArithmeticTypedEnvironmentSyntax.typing_rename].
Qed.
End ArithmeticFusedHiddenFactorHistories.
Print Assumptions ArithmeticFusedHiddenFactorHistories.square.
Print Assumptions ArithmeticFusedHiddenFactorHistories.sweep.
Print Assumptions ArithmeticFusedHiddenFactorHistories.at_application.
