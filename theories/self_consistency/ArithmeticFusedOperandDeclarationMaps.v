(** The three original declaration maps persist under a binder read in
    the operand checker. The original typing table still provides every
    source lookup even when the two checker bounds differ. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets ArithmeticTypingContext
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSortRanks
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicSortedChildren ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicDeclarationExtension ArithmeticFusedSymbolicDeclarationMap ArithmeticFusedSymbolicFreshLookup
 ArithmeticFusedPathDeclaration ArithmeticFusedPathDeclarationOlder ArithmeticFusedPathDeclarationSelected ArithmeticFusedPathDeclarationOlderMap ArithmeticFusedPathDeclarationOlderStep
 ArithmeticCapturedBinderRows ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticPolynomialWorkerScope ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetCarrier ArithmeticFixedOriginOperations ArithmeticScopeSerialization
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticRankStampNodes ArithmeticDiscreteOrder ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticParallelPassObservation.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOperandSourcePrefix ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedPathDeclarationSelectedSort.
Module ArithmeticFusedOperandDeclarationMaps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation below:=ArithmeticFusedSymbolicDeclarationMap.mapped. Local Abbreviation selected:=ArithmeticFusedPathDeclarationSelected.tracked.
Local Abbreviation older:=ArithmeticFusedPathDeclarationOlderMap.tracked. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation held:=ArithmeticFusedOperandSourcePrefix.held.
Local Abbreviation code F b:=(fact(ArithmeticTypingOffsetParameters.out_original F)(Succ(ArithmeticTypingOffsetParameters.out_bound F))Code[b]).
Local Opaque iterate.

Definition maps Q F (r:nat->term)n k C D u:=
 And(below Q F n k u C D)(And(selected Q F(r 3)k C)(And(older Q F(r 0)k C D)(held Q F(r 0)(r 1)n k C))).
Lemma maps_ren Q F r n k C D u f:rename_formula f(maps Q F r n k C D u)=maps(rename_parameters f Q)(Oren f F)(rr f r)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u).
Proof. unfold maps;cbn[rename_formula];rewrite ArithmeticFusedSymbolicDeclarationMap.mapped_ren,ArithmeticFusedPathDeclarationSelected.tracked_ren,ArithmeticFusedPathDeclarationOlderMap.tracked_ren,ArithmeticFusedOperandSourcePrefix.held_ren;reflexivity. Qed.

Lemma maps_sub Q F r n k C D u f:subst_formula f(maps Q F r n k C D u)=
 maps(subst_parameters f Q)(ArithmeticTypingOffsetParameters.subst_parameters f F)(fun i=>subst_term f(r i))
 (subst_term f n)(subst_term f k)(subst_term f C)(subst_term f D)(subst_term f u).
Proof. unfold maps;cbn[subst_formula];rewrite ArithmeticFusedSymbolicDeclarationMap.mapped_sub,ArithmeticFusedPathDeclarationSelected.tracked_sub,ArithmeticFusedPathDeclarationOlderMap.tracked_sub,ArithmeticFusedOperandSourcePrefix.held_sub;reflexivity. Qed.
Lemma maps_bounded Q F r n k C D u:bounded(maps Q F r n k C D u).
Proof. unfold maps;repeat apply bounded_and;[apply ArithmeticFusedSymbolicDeclarationMap.bounded_map|apply ArithmeticFusedPathDeclarationSelected.bounded_tracked|apply ArithmeticFusedPathDeclarationOlderMap.bounded_tracked|apply ArithmeticFusedOperandSourcePrefix.held_bounded]. Qed.

Theorem initial G Q F T R budget v r p q root s D C (base:basis G Q F T R budget v r p q root s D C):
 derives G(maps Q F r(s 0)(s 2)(s 1)D(s 3)).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationHead.ready base). pose(fr:=ArithmeticFusedPathDeclarationHead.frame base).
 pose(st:=ArithmeticFusedPathDeclarationHead.start base). pose(cut:=ArithmeticFusedPathDeclarationHead.cut0 base). pose(ctx:=ArithmeticFusedPathDeclarationHead.ctx base).
 pose(live:=ArithmeticFusedPathDeclarationHead.physical base). pose(hit:=and_left _ _ _ (and_right _ _ _ live)).
 pose(formed:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ (and_left _ _ _ (and_right _ _ _ rd)))
  (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ live))))).
 apply and_intro;[exact(imp_elim _ _ _ (ArithmeticFusedPathDeclaration.travel _ _ _ _ _ _ _ _ _ _ _ _ _ rd fr st cut hit)formed)|apply and_intro].
 - exact(ArithmeticFusedPathDeclarationSelected.travel _ _ _ _ _ _ _ _ _ _ _ _ _ rd cut ctx hit).
 - apply and_intro;[exact(ArithmeticFusedPathDeclarationOlder.travel _ _ _ _ _ _ _ _ _ _ _ _ rd fr st cut ctx hit)|].
   pose(bounds:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ (and_left _ _ _ live)).
   pose(size:=and_left _ _ _ (and_right _ _ _ bounds)).
   pose(root_size:=transitive _ _ _ _ (ArithmeticFusedPathDeclarationSelectedSort.context_order _ _ _ _ _ _ _ _ hit)size).
   apply imp_intro,under;exact(and_right _ _ _ (ArithmeticFusedPathDeclarationSourcePrefix.travel _ _ _ _ _ _ _ _ _ _ _ _ _ rd(and_left _ _ _ st)cut ctx root_size hit)).
Qed.

Lemma compact_config G Q K N F T R budget v r (res:sup G Q K N F T R budget v r):derives G(cfg K F T R budget r).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready res). pose(lim:=ArithmeticFusedPathDeclarationProductRanks.ksize res).
 assert(bound:derives G(Le(ceil v)budget))by(eapply transitive with(t:=iterate 1200 v);[apply height_monotone;lia|exact(ArithmeticFusedPathDeclarationProductRanks.credit res)]).
 apply and_intro;[exact(ArithmeticFusedPathDeclarationProductRanks.compact res)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ rd))|]].
 apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))|apply and_intro;[exact(transitive _ _ _ _ (and_left _ _ _ lim)bound)|apply and_intro]].
 - exact(transitive _ _ _ _ (and_right _ _ _ lim)bound).
 - exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rd))))).
Qed.

Lemma selected_step G Q F T R budget r k C a (rd:derives G(cfg Q F T R budget r))(parent:derives G(selected Q F(r 3)k C)):
 derives G(selected Q F(r 3)(Succ k)(xt C a)).
Proof.
 apply ArithmeticFusedPathDeclarationSelected.introduce;intros J f X m lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 pose(b:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup [xt(rn f C)(rn f a);Succ(rn f k);X]1 lk))).
 exact(ArithmeticFusedPathDeclarationSelected.at_lookup _ _ _ _ _ _ _
 (ArithmeticFusedPathDeclarationSelected.step _ _ _ _ _ _ (rr f r)(rn f k)(rn f C)(rn f a)ltac:(lift m rd ArithmeticFusedSymbolicOffsetSite.config_ren)b
 ltac:(lift m parent ArithmeticFusedPathDeclarationSelected.tracked_ren))lk).
Qed.

Lemma older_step G Q F T R budget r k C D b a (rd:derives G(cfg Q F T R budget r))
 (room:derives G(Le(xt D b)(ArithmeticTypingOffsetParameters.context_bound F)))(cb:derives G(code F b))(parent:derives G(older Q F(r 0)k C D)):
 derives G(older Q F(r 0)(Succ k)(xt C a)(xt D b)).
Proof.
 apply ArithmeticFusedPathDeclarationOlderMap.introduce;intros J f i X m above lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk|-*.
 pose(small:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ above)
 (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[xt(rn f C)(rn f a);Succ i;X]1 lk)))).
 pose proof(m _ room)as room1;cbn[rename_formula]in room1;rewrite ArithmeticBinaryConstructors.binary_rename in room1.
 eapply(ArithmeticFusedPathDeclarationOlderMap.at_lookup _ _ _ _ _ _ _ i X);[|exact above|exact lk].
 eapply(ArithmeticFusedPathDeclarationOlderStep.step _ _ _ _ _ _ (rr f r)(rn f k)(rn f C)(rn f D)(rn f b)(rn f a)
 ltac:(lift m rd ArithmeticFusedSymbolicOffsetSite.config_ren)small room1 ltac:(lift m cb fact_rename)ltac:(lift m parent ArithmeticFusedPathDeclarationOlderMap.tracked_ren)).
Qed.

Theorem extend G Q K N F T R budget v r n k C D u V a b x h ur g
 (res:sup G Q K N F T R budget v r)(dep:derives G(depth(r 0)k n))(window:derives G(win(ceil v)C D))(small:derives G(Le(xt C a)(ceil v)))
 (pt:derives G(point Q F r n k C D u V))(parent:derives G(maps Q F r n k C D u))(old:derives G(ty Q(Succ n)C a g))
 (op:derives G(row K n k u a x h b))(sh:derives G(raw K Shift[Zero;u;ur])):
 derives G(maps Q F r(Succ n)(Succ k)(xt C a)(xt D b)ur).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready res). pose(lim:=ArithmeticFusedPathDeclarationProductRanks.ksize res).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd))). pose(mf:=and_left _ _ _ alloc).
 pose(base:=and_left _ _ _ (and_right _ _ _ alloc)). pose(credit:=ArithmeticFusedPathDeclarationProductRanks.credit res).
 pose(qinc:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ rd). pose(kinc:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ (compact_config _ _ _ _ _ _ _ _ _ _ res)).
 pose(o:=ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ kinc op).
 pose(bsc:=ArithmeticTypingOffsetCarrier.readback_scope G true F n x h b mf(and_right _ _ _ o)).
 pose(cb:=ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ (ArithmeticTypingOffsetModels.scope_original _ _ mf)(ArithmeticTypingOffsetModels.target_original _ _ mf)
 (ArithmeticTypingOffsetInsertion.serialization_capacity _ _ mf)bsc).
 pose(big:=transitive _ _ _ _ (ArithmeticFusedPathDeclarationProductWindow.tight G v(xt C a)(xt D b)
 (ArithmeticFusedSymbolicSortedChildren.extend_window _ _ _ _ _ _ window(transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ op))(and_right _ _ _ lim)))small)credit).
 pose(espace:=transitive _ _ _ _ big(transitive _ _ _ _ (increasing 390 G budget)(transitive _ _ _ _ base(ArithmeticTypingOffsetModels.source_context_bound _ _ mf)))).
 apply and_intro;[|apply and_intro;[exact(selected_step _ _ _ _ _ _ _ _ _ _ rd(and_left _ _ _ (and_right _ _ _ parent)))|
 apply and_intro;[exact(older_step _ _ _ _ _ _ _ _ _ _ _ _ rd espace cb(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ parent))))|
 exact(ArithmeticFusedOperandSourcePrefix.extend _ _ _ _ _ _ _ _ _ _ _ rd dep(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parent))))]] ].

 assert(nb:derives G(Le(Succ n)budget)).
 {eapply transitive;[exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))))]. }
 assert(ub:derives G(Le u budget)).
 {eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Shift[Zero;u;ur]1 sh))|].
  eapply transitive;[exact(and_left _ _ _ lim)|eapply transitive with(t:=iterate 1200 v);[apply height_monotone;lia|exact credit]]. }
 assert(cap:derives G(Le(ArithmeticPolynomialWorkerScope.capacity(ArithmeticProjectedBinderBudget.data budget))(ArithmeticTypingOffsetParameters.scope_bound F))).
 {eapply transitive;[apply ArithmeticProjectedBinderBudget.scope_price|exact(transitive _ _ _ _ base(ArithmeticTypingOffsetModels.source_scope_bound _ _ mf))]. }
 pose(oldscope:=ArithmeticProjectedBinderOffsets.domain_scope G F(ArithmeticProjectedBinderBudget.data budget)n u mf cap
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ nb)(increasing 307 G budget))(transitive _ _ _ _ ub(increasing 307 G budget))
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))).
 pose(decl:=ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ mf(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ qinc old)).
 pose(slots:=fun l:nat=>nth l[n;k;u;a;x;h;b]Zero).
 apply(ArithmeticFusedSymbolicDeclarationExtension.extension G Q F slots C D ur);apply and_intro;[exact mf|apply and_intro;[exact qinc|apply and_intro]].
 - apply and_intro;[exact(ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ dep)|apply and_intro;[exact(ArithmeticTypingOffsetModels.scope_input_fact _ _ _ _ mf oldscope)|apply and_intro;[exact decl|exact o]]].
 - apply and_intro;[exact(transitive _ _ _ _ nb(transitive _ _ _ _ (increasing 347 G budget)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ alloc)))))|apply and_intro;[exact espace|apply and_intro]].
   + exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ pt)))).
   + apply and_intro;[exact cb|apply and_intro;[exact(ArithmeticFusedSymbolicDeclarationExtension.raw_shift _ _ _ _ _ mf kinc sh)|exact(and_left _ _ _ parent)]].
Qed.
End ArithmeticFusedOperandDeclarationMaps.
Print Assumptions ArithmeticFusedOperandDeclarationMaps.initial.
Print Assumptions ArithmeticFusedOperandDeclarationMaps.extend.
