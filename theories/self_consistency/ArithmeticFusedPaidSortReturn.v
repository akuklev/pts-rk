(** The original caller's sort read supplies both substitutions at the
    retained cutoff. Its substituted classifier has a singleton history
    at the original sort. The operand digit can be on a different pass. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourcePackets ArithmeticProjectedRawInput ArithmeticFusedPathDeclarationPrefixPrice ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticClauseFormula ArithmeticCountedModelBounds ArithmeticConstructedSubstitutionSyntax ArithmeticOperationLeaves ArithmeticFactTransport
 ArithmeticSubstitutionCrossModel ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticArgumentPruning
 ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassObservation ArithmeticNormalHistoryConstructors ArithmeticNormalHistorySyntax
 ArithmeticFusedPaidCopiedReturn ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedMarkedOperandHistory ArithmeticNeutralTraceReadback
 ArithmeticFusedSpineSortResult ArithmeticSortEndpointTyping ArithmeticTypedSourceLeafPackets ArithmeticSourceSubstitutionReadbackPrice ArithmeticPairDeductions
 ArithmeticReadbackSortGrade ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds ArithmeticFusedZeroBinderPrice
 ArithmeticNormalCallBounds ArithmeticNormalConstructors ArithmeticScopeConstructors ArithmeticDiscreteOrder ArithmeticFusedSymbolicFiringProduct ArithmeticCallBounds ArithmeticNeutralClassifierReadback ArithmeticFusedPaidFiringRead ArithmeticBinaryConstructors.
Module ArithmeticFusedPaidSortReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw W R k u t x:=(fact R(Succ W)Substitute[k;u;t;x]). Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation receipt P:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Opaque iterate.
Local Ltac size_up m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

Lemma edges G Q v n k u t h c x W R Z (mq:derives G(conditions Q))(bs:derives G(Le(syntax_bound Q)v))(bn:derives G(Le(normal_bound Q)v))
 (cut:derives G(Le k n))(su:sc G n u)(nn:derives G(Le n v))(uu:derives G(Le u v))
 (rd:derives G(read Q(Succ n)t h(srt c)))(mw:derives G(model W R(Succ W)))(before:derives G(raw W R k u t x))
 (use:forall J f I T,mv G J f->derives J(model I T(Succ I))->derives J(raw I T(rn f k)(rn f u)(rn f t)(rn f x))->
   derives J(raw I T(rn f k)(rn f u)(srt(rn f c))(srt(rn f c)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticFusedPathDeclarationPrefixPrice.chains G Q v n k u t h(srt c)Z mq bs bn cut su nn uu rd).
 intros J f i m _ pack;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact pack];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?P::?K) _=>pose(inc:=ArithmeticSourceModelWitnesses.under_block 9 J(ArithmeticConstructedSubstitutionSyntax.storage(iterate 142(rn f v)))P);
   pose(data0:=here K P);pose(C:=P::K)end.
 pose(g:=fun i=>9+i). pose(fg:=fun i=>g(f i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m inc).
 pose(I:=ArithmeticCountedModelBounds.sub(iterate 142(rn fg v))). pose(T:=Var 8).
 assert(point0:derives C(ArithmeticConstructedSubstitutionSyntax.point(iterate 142(rn fg v))(rn fg n)(rn fg k)(rn fg u)(rn fg u)Zero(rn fg t)(rn g i)(srt(rn fg c))
   (Var 8)(Var 7)(Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0))).
 {refine(eq_rect _ (derives C)data0 _ _);unfold ArithmeticClauseFormula.up;rewrite iterate_rename;
  repeat rewrite rename_term_comp;rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. }
 assert(mt:derives C(model I T(Succ I)))by field point0.
 assert(a:derives C(raw I T(rn fg k)(rn fg u)(rn fg t)(Var 2)))by field point0.
 assert(b:derives C(raw I T(rn fg k)(rn fg u)(srt(rn fg c))(Var 1)))by field point0.
 pose(ea:=ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ _ _ _ _ _ mt ltac:(lift both mw model_rename)a ltac:(lift both before fact_rename)).
 pose(eb:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ mt b).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply(use C fg I T both mt);eapply ArithmeticFactTransport.transport;[|exact a| |exact b];eqs.
Qed.

Definition pass Q v T i:=nth i [v;syntax_table Q;syntax_bound Q;normal_table Q;normal_bound Q;T;syntax_table Q;Succ(syntax_bound Q)]Zero.
Lemma singleton G Q v n z X (mq:derives G(conditions Q))(sb:derives G(Le(syntax_bound Q)v))(nb:derives G(Le(normal_bound Q)v))(zz:derives G(Le z v))
 (use:forall J f p,mv G J f->derives J(fr p)->derives J(fee p Zero(rn f v))->derives J(hist(p 0)(p 5)(rn f n)(rn f z)(rn f z)Zero(rn f z))->derives J(rename_formula f X)):
 derives G X.
Proof.
 eapply ex_elim;[exact(ArithmeticWorkerBodyParallelProgram.exists_model G v(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q)))|].
 match goal with |-derives (?P::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G P);pose(J:=P::K);pose(table:=and_right _ _ _ (here K P))end.
 pose(Q1:=rename_parameters S Q). pose(v1:=rn S v). pose(p:=pass Q1 v1(Var 0)).
 pose(mm:=ltac:(lift m mq conditions_rename):derives J(conditions Q1)).
 apply(use J S p m).
 - apply and_intro;[exact(original_model _ _ mm)|apply and_intro;[exact(normal_model _ _ mm)|exact table]].
 - unfold fee;apply and_intro;[apply increasing|apply and_intro;[|apply and_intro]];first[apply zero|eapply transitive;[exact(m _ sb)|apply increasing]|eapply transitive;[exact(m _ nb)|apply increasing]].
 - exact(ArithmeticNormalHistoryConstructors.singleton J v1 (Var 0)(rn S n)(rn S z)(m _ zz)).
Qed.

Theorem trace G Q v n k u t h c x W R Z (mq:derives G(conditions Q))(bs:derives G(Le(syntax_bound Q)v))(bn:derives G(Le(normal_bound Q)v))
 (cut:derives G(Le k n))(su:sc G n u)(nn:derives G(Le n v))(uu:derives G(Le u v))
 (rd:derives G(read Q(Succ n)t h(srt c)))(mw:derives G(model W R(Succ W)))(before:derives G(raw W R k u t x))
 (use:forall J f I T p,mv G J f->derives J(model I T(Succ I))->derives J(raw I T(rn f k)(rn f u)(rn f t)(rn f x))->
  derives J(raw I T(rn f k)(rn f u)(srt(rn f c))(srt(rn f c)))->derives J(fr p)->derives J(fee p Zero(rn f v))->
  derives J(hist(p 0)(p 5)(rn f n)(srt(rn f c))(srt(rn f c))Zero(srt(rn f c)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(zz:derives G(Le(srt c)v))by(exact(transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field G Q (Succ n)t h(srt c)3 rd)bn)).
 eapply(edges G Q v n k u t h c x W R Z mq bs bn cut su nn uu rd mw before).
 intros J f I T m mt a b. pose(Q1:=rename_parameters f Q).
 pose proof(m _ zz)as size;cbn[rename_formula]in size;
 rewrite ArithmeticArgumentPruning.unary_rename in size.
 eapply(singleton J Q1(rn f v)(rn f n)(srt(rn f c))_ ltac:(lift m mq conditions_rename)(m _ bs)(m _ bn)size).
 intros K g p more fp fee0 walk. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun i=>g(f i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof(more _ a)as a1;rewrite fact_rename in a1;cbn[map rename_term]in a1;repeat rewrite rename_term_comp in a1.
 pose proof(more _ b)as b1;rewrite fact_rename in b1;cbn[map rename_term]in b1;rewrite ArithmeticArgumentPruning.unary_rename in b1;
 repeat rewrite rename_term_comp in b1.
 rewrite rename_term_comp in fee0;rewrite ArithmeticArgumentPruning.unary_rename,!rename_term_comp in walk.
 exact(use K fg (rn g I)(rn g T)p both ltac:(lift more mt model_rename)a1 b1 fp fee0 walk).
Qed.

Lemma normal_sort G Q M v n t h c (mq:derives G(conditions Q))(mm:derives G(conditions M))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))(nn:derives G(Le n v))
 (rd:derives G(read Q(Succ n)t h(srt c))):derives G(ArithmeticHereditaryNormalSyntax.normal M n(srt c)).
Proof.
 pose(zb:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field G Q(Succ n)t h(srt c)3 rd)cn).
 assert(cb:derives G(Le c v))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact zb]).
 pose(room:=ArithmeticSortEndpointTyping.funding G M M v n Zero c mm mm (transitive _ _ _ _ (height_monotone 256 1264 ltac:(lia)G v)bs)
   (transitive _ _ _ _ (height_monotone 256 1264 ltac:(lia)G v)bn)nn(zero G v)cb).
 assert(cap:derives G(Le(ArithmeticReadbackScopeBounds.limit(syntax_bound Q)(normal_bound Q))(syntax_bound M))).
 {eapply transitive;[apply(ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticReadbackScopeBounds.limit_subst eq_refl);[exact cs|exact cn]|].
  eapply transitive;[|exact bs];apply height_monotone,Nat.leb_le;vm_compute;reflexivity. }
 pose(scoped:=ArithmeticReadbackScopes.scoped G ArithmeticReadbackScopeSyntax.NormalRead true _ _ _ _ _ _ (Succ n)t h(srt c)cap
  (original_model _ _ mq)(original_model _ _ mm)(normal_model _ _ mq)rd).
 eapply ex_elim;[exact(ArithmeticReadbackSortGrade.scoped G M(Succ n)c(original_model _ _ mm)scoped)|].
 match goal with |-derives (?P::?K) _=>pose(J:=P::K);pose(m:=ArithmeticSourceModelWitnesses.under_binder G P);pose(num:=and_right _ _ _ (here K P))end.
 pose(M1:=rename_parameters S M). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose proof(m _ room)as fund;rewrite ArithmeticFusedSpineSortResult.room_ren in fund.
 assert(sc0:derives J(fact(syntax_table M1)(Succ(syntax_bound M1))Scope[rn S n;srt(rn S c)])).
 {eapply(ArithmeticScopeConstructors.leaf _ false);[exact(original_model _ _ cfg)|exact num|apply eq_reflexivity|field fund]. }
 unfold shift_formula;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticArgumentPruning.unary_rename.
 eapply ArithmeticNormalConstructors.atomic;[exact(normal_model _ _ cfg)| |eapply transitive;[apply(ArithmeticNormalCallBounds.kind_bound _ true)|field fund]].
 eapply(ArithmeticNormalConstructors.leaf _ false);[exact(normal_model _ _ cfg)|exact sc0|eapply transitive;[apply(ArithmeticNormalCallBounds.kind_bound _ false)|field fund]].
Qed.

Theorem classifier G Q M r v n k B x old new endpoint H len idx y operand t c h W R
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(fr0:derives G(fr r))
 (bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))(uu:derives G(Le operand v))(nn:derives G(Le n v))
 (bb:derives G(Le B v))(yy:derives G(Le y(iterate 650 v)))
 (so:sc G n operand)(sx:sc G n x)(sy:sc G n y)(sB:sc G(Succ n)B)
 (cut:derives G(Le k n))(head:derives G(read Q(Succ n)t h(srt c)))
 (ad:adv G n B x old new)(loc:derives G(pos r n x endpoint len H idx y))
 (mw:derives G(model W R(Succ W)))(before:derives G(raw W R k operand t old)):
 derives G(receipt M n y B(srt c)).
Proof.
 pose(zb:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field G Q(Succ n)t h(srt c)3 head)cn).
 pose(nz:=normal_sort G Q M v n t h c mq mm cs cn bs bn nn head).
 eapply(trace G Q v n k operand t h c old W R _ mq cs cn cut so nn uu head mw before).
 intros J f I T p m mt a b fp fee0 walk;rewrite ArithmeticNeutralClassifierReadback.receipt_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ nz)as z1;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticArgumentPruning.unary_rename in z1.
 pose proof(m _ head)as rd;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticArgumentPruning.unary_rename in rd.
 assert(zz:derives J(Le(srt(rn f c))(iterate 301(rn f v)))).
 { eapply transitive;[|apply increasing];rewrite <-ArithmeticArgumentPruning.unary_rename;exact(m _ zb). }
 exact(ArithmeticFusedPaidCopiedReturn.classifier_at_cut J (rename_parameters f Q)(rename_parameters f M)(ArithmeticParallelPassObservation.ren f r)p(rn f v)
   (rn f n)(rn f k)(rn f B)(rn f x)(rn f old)(rn f new)(rn f endpoint)(rn f H)(rn f len)(rn f idx)(rn f y)(srt(rn f c))(rn f operand)(rn f t)
   (srt(rn f c))(rn f h)(srt(rn f c))Zero(srt(rn f c))I T ltac:(lift m mq conditions_rename)ltac:(lift m mm conditions_rename)
   ltac:(lift m fr0 ArithmeticParallelPassObservation.frame_rename)fee0 ltac:(size_up m bs)ltac:(size_up m bn)(m _ cs)(m _ cn)(m _ uu)(m _ nn)(m _ bb)ltac:(size_up m yy)zz
   (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m so)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx)
   (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sy)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sB)
   (m _ cut)rd z1 (ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m ad)ltac:(lift m loc ArithmeticFusedMarkedOperandHistory.position_ren)mt a b fp walk).
Qed.
End ArithmeticFusedPaidSortReturn.
Print Assumptions ArithmeticFusedPaidSortReturn.normal_sort.
Print Assumptions ArithmeticFusedPaidSortReturn.trace.
Print Assumptions ArithmeticFusedPaidSortReturn.classifier.
