(** The predecessor read of the annotation determines the extended
    context. A second read at that same predecessor, now under the binder,
    constructs the original product or lambda in the compact checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeClock
 ArithmeticDevelopedTypingClockOffset ArithmeticDevelopedTypingReadClock ArithmeticDevelopedCompactPackage ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticWorkerBodyLabelledLambda
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticTypingRowDescent
 ArithmeticRankStampNodes ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetRoot ArithmeticSourceModelWitnesses
 ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticCallBounds ArithmeticArgumentPruning.
Module ArithmeticDevelopedReadTreeBinder.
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
Lemma from_right G lam K v n k u ur a b ar da x
 (mk:derives G(conditions K))(paid:derives G(cash v K))(size:derives G(Le(binder lam a b)(base v)))
 (nn:derives G(Le n(base v)))(kk:derives G(Le k(base v)))(uu:derives G(Le u(base v)))
 (sh:derives G(raw K u ur))(left:derives G(rec true K v n k u a ar da x))
 (right:derives G(result true K v(Succ n)(Succ k)ur b)):derives G(result true K v n k u(binder lam a b)).
Proof.
 eapply(ArithmeticDevelopedReadTreeWitness.use _ _ _ _ _ _ _ _ _ right);intros J f br db y more right0.
 unfold binder in size|-*.
 rewrite ArithmeticDevelopedReadTreeWitness.result_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ size)as bs;cbn[rename_formula]in bs;rewrite ArithmeticBinaryConstructors.binary_rename in bs.
 unfold base in bs;rewrite iterate_rename in bs.
 pose(left0:=ltac:(lift more left ArithmeticDevelopedReadTreeWitness.rec_ren):derives J(rec true(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f a)(rn f ar)(rn f da)(rn f x))).
 pose(money:=ltac:(lift more paid ArithmeticDevelopedCompactPackage.funded_ren):derives J(cash(rn f v)(rm f K))).
 pose(model0:=ltac:(lift more mk conditions_rename):derives J(conditions(rm f K))).
 pose(link:=ltac:(lift more sh fact_rename):derives J(raw(rm f K)(rn f u)(rn f ur))).
 pose(to_base:=fun t(h:derives G(Le t(base v)))=>more _ h).
 assert(space:forall t,derives G(Le t(base v))->derives J(Le(rn f t)(base(rn f v)))).
 { intros t h;pose proof(to_base t h)as h0;cbn[rename_formula]in h0;unfold base in h0;rewrite iterate_rename in h0;exact h0. }
 destruct lam;eapply ArithmeticDevelopedReadTreeWitness.pack;
 [exact(ArithmeticDevelopedReadTreeNodes.completed J ArithmeticBinaryConstructors.LamNode _ _ _ _ _ _ _ _ _ _ _ _ _ _ model0 money bs(space _ nn)(space _ kk)(space _ uu)link left0 right0)|
  exact(ArithmeticDevelopedReadTreeNodes.completed J ArithmeticBinaryConstructors.PiNode _ _ _ _ _ _ _ _ _ _ _ _ _ _ model0 money bs(space _ nn)(space _ kk)(space _ uu)link left0 right0)].
Qed.
Theorem at_left G lam Q K F T R budget v r j n k E D u ur a b ca av B ar da x
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(paid:derives G(cash v K))
 (typed_clock:derives G(stamp Q K M F v r(low Q)))(previous:derives G(tick Q K M F v r(cap Q)j))
 (site:derives G(scene Q F v r n k E D u))(fit:derives G(Le j(low Q)))
 (root:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(size:derives G(Le(binder lam a b)(normal_bound Q)))
 (dom:derives G(obs Q M j(Succ n)E a(sort ca)))(body:derives G(obs Q M j(Succ(Succ n))(xt E a)b B))
 (numeral:derives G(ArithmeticTypedSourcePackets.nat_value M ca av))(sh:derives G(raw K u ur))
 (left:derives G(rec true K v n k u a ar da x)):derives G(result true K v n k u(binder lam a b)).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(typed:=and_left _ _ _ (and_left _ _ _ dom)).
 pose(bt:=and_left _ _ _ (and_left _ _ _ body)).
 pose(row0:=ArithmeticDevelopedReadTreeNodes.compact _ _ _ _ _ _ _ _ _ _ left).
 pose(full:=and_intro _ _ _ (and_left _ _ _ dom)(ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mq typed)).
 pose(sx:=ArithmeticFusedOperandStamp.sorted_at G Q K M F T R budget v r(low Q)a n k E D u ca ar da x res typed_clock site(reflexive _ _)full row0).
 pose(nf:=ArithmeticFusedPathDeclarationSortRanks.normal _ _ _ _ _ _ _ _ _ _ _ (ArithmeticFusedPathDeclarationProductRanks.compact res)
  (ArithmeticFusedPathDeclarationProductRanks.normal res)(ArithmeticFusedPathDeclarationProductRanks.ksize res)(ArithmeticFusedPathDeclarationProductRanks.paid res)row0).
 pose(srt:=and_intro _ _ _ sx numeral).
 pose(ctx:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 bt)(transitive _ _ _ _ qb(increasing 1150 G v))).
 pose(child:=ArithmeticFusedOperandScene.extend G Q K M F T R budget v r n k E D u a x ar da ur(sort ca)ca av res site ctx typed row0 sh nf srt).
 pose(repl:=ArithmeticDevelopedTypingClockOffset.at_scene _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res child root bt).
 pose(right:=ArithmeticDevelopedReadTreeClock.use G Q K M F v r(cap Q)j(Succ n)(Succ k)(xt E a)(xt D x)ur b B previous
  (and_intro _ _ _ child(and_intro _ _ _ repl(and_intro _ _ _ fit body)))).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed)).
 pose(kk:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ site))).
 pose(u0:=ArithmeticDevelopedTypingClockOffset.at_scene _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res site root typed).
 eapply(from_right G lam K v n k u ur a b ar da x (ArithmeticFusedPathDeclarationProductRanks.compact res)paid);[| | | |exact sh|exact left|exact right].
 - exact(transitive _ _ _ _ size(transitive _ _ _ _ qb(increasing 794 G v))).
 - exact(transitive _ _ _ _ nn(transitive _ _ _ _ qb(increasing 794 G v))).
 - exact(transitive _ _ _ _ kk(transitive _ _ _ _ nn(transitive _ _ _ _ qb(increasing 794 G v)))).
 - exact(transitive _ _ _ _ u0(transitive _ _ _ _ (monotone 21 _ _ _ qb)(height_monotone 21 794 ltac:(lia)G v))).
Qed.
End ArithmeticDevelopedReadTreeBinder.
Print Assumptions ArithmeticDevelopedReadTreeBinder.at_left.
