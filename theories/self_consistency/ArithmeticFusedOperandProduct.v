(** Both children of an original normal product are proper subterms.
    Their sort queries use the actual compact reads of the parent and
    the source rule's own two sort codes and maximum. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandQuery ArithmeticFusedOperandStamp ArithmeticFusedOperandClock ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationSortRanks
 ArithmeticProductEndpointTyping ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticFusedSymbolicTargetWindow ArithmeticTypedSourceTransfer
 ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticRankStampNodes
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceModelWitnesses ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceStageSelection
 ArithmeticRelativeArgumentPruning ArithmeticTypingInversion ArithmeticRelativeHornCases ArithmeticNormalizedFacts ArithmeticGuardedPlateauDescent
 ArithmeticProjectedBinderWeakening ArithmeticFusedSymbolicReachedSort.
Module ArithmeticFusedOperandProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation xt:=(binary GExtend). Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation src:=ArithmeticFusedPathDeclarationProductSource.fields. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation key:=ArithmeticGuardedPlateauDescent.key.
Local Abbreviation prior:=ArithmeticFusedOperandQuery.prior. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma original G Q N j n C U B X Z (mq:derives G(conditions Q))(mn:derives G(conditions N))(old:derives G(obs Q N j n C(pi U B)X))
 (use:forall J f a av b bv c cv,mv G J f->derives J(src(rename_parameters f Q)(rename_parameters f N)(rn f j)(rn f n)(rn f C)(rn f U)(rn f B)(rn f X)a av b bv c cv)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(typed:=and_left _ _ _ (and_left _ _ _ old)). pose(before:=ArithmeticFusedOperandClock.instance G Q j(key n C(pi U B)X)(and_left _ _ _ typed)(and_right _ _ _ old)).
 eapply ArithmeticTypingRowDescent.use_point;[exact before|];intros J f m table L ht hl clock.
 pose(P:=rename_parameters f Q). pose proof(m _ (and_right _ _ _ (and_left _ _ _ old)))as norm;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in norm.
 assert(actual:derives J(ArithmeticFusedPathDeclarationProductSource.rule P L(rn f n)(rn f C)(rn f U)(rn f B)(rn f X))).
 {unfold ArithmeticFusedPathDeclarationProductSource.rule;eapply ArithmeticRelativeArgumentPruning.prune;[exact(ArithmeticTypingInversion.typing_plan TPi)|reflexivity|].
  eapply ArithmeticRelativeHornCases.prune;[apply ArithmeticNormalizedFacts.selection|].
  rewrite ArithmeticGuardedPlateauDescent.key_ren,ArithmeticBinaryConstructors.binary_rename in clock;exact(and_right _ _ _ clock). }
 eapply(ArithmeticFusedPathDeclarationProductSource.select J P(rename_parameters f N)(rn f j)(rn f n)(rn f C)(rn f U)(rn f B)(rn f X)table L _
 ltac:(lift m mq conditions_rename)ltac:(lift m mn conditions_rename)norm ht hl(and_left _ _ _ clock)actual).
 intros H g a av b bv c cv more data0;rewrite ArithmeticDomainSyntax.rename_formula_comp;unfold P in data0;rewrite !ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in data0.
 exact(use H(fun i=>g(f i))a av b bv c cv(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)data0).
Qed.

Definition children_at G Q K N F v r j U B:=(derives G(prior Q K N F v r(pi U B))+derives G(ArithmeticFusedOperandStamp.row Q K N F v r j))%type.
Lemma children_up G Q K N F v r j U B J f(m:mv G J f)(way:children_at G Q K N F v r j U B):
 children_at J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f j)(rn f U)(rn f B).
Proof. destruct way as [ih|clock].
 - left;pose proof(m _ ih)as p;rewrite ArithmeticFusedOperandQuery.prior_ren,ArithmeticBinaryConstructors.binary_rename in p;exact p.
 - right;lift m clock ArithmeticFusedOperandStamp.row_ren.
Defined.

Lemma child G Q K N F T R budget v r j U B n k C D u t c x h y
 (res:sup G Q K N F T R budget v r)(way:children_at G Q K N F v r j U B)(strict:derives G(Le(Succ t)(pi U B)))
 (geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))(old:derives G(obs Q N j(Succ n)C t(srt c)))(rd:derives G(row K n k u t x h y)):
 derives G(ty(dst F T R)n D y(srt c)).
Proof. destruct way as [ih|clock].
 - exact(ArithmeticFusedOperandQuery.lower_sort G Q K N F T R budget v r(pi U B)t j n k C D u c x h y res ih strict geo fit old rd).
 - exact(ArithmeticFusedOperandStamp.sorted_at G Q K N F T R budget v r j t n k C D u c x h y res clock geo fit old rd).
Qed.

Lemma at_children G Q K N F T R budget v r j n k C D u U B X x h y l a av b bv c cv
 (M:=dst F T R)(res:sup G Q K N F T R budget v r)(ih:children_at G Q K N F v r j U B)(geo:derives G(scene Q F v r n k C D u))
 (fit:derives G(Le j(low Q)))(source:derives G(src Q N j(Succ n)C U B X a av b bv c cv))(op:derives G(row K n k u(pi U B)x h y))
 (children:derives G(fields K false n k u U B x h y l)):derives G(ty M n D y(srt c)).
Proof.
 pose(qsize:=ArithmeticFusedPathDeclarationProductRanks.qsize res). pose(sz:=ArithmeticFusedPathDeclarationProductRanks.ksize res).
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))). pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res).
 pose(inc0:=ArithmeticFusedPathDeclarationProductRanks.incl res). pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid res).
 assert(left:derives G(row K n k u U(l 1)(l 3)(l 5)))by field children.
 assert(right:derives G(row K(Succ n)(Succ k)(l 0)B(l 2)(l 4)(l 6)))by field children.
 assert(dom:derives G(obs Q N j(Succ n)C U(srt a)))by(apply ArithmeticFusedPathDeclarationApplicationSource.together;field source).
 assert(cod:derives G(obs Q N j(Succ(Succ n))(xt C U)B(srt b)))by(apply ArithmeticFusedPathDeclarationApplicationSource.together;field source).
 pose(da:=child G Q K N F T R budget v r j U B n k C D u U a(l 1)(l 3)(l 5)
 res ih(ArithmeticBinaryConstructors.first_bound G TPi U B)geo fit dom left).
 pose(dn:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k u U(l 1)(l 3)(l 5)mk mm sz room left).
 pose(bn:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v(Succ n)(Succ k)(l 0)B(l 2)(l 4)(l 6)mk mm sz room right).
 pose(gu:=and_left _ _ _ (and_left _ _ _ dom)). pose(gb:=and_left _ _ _ (and_left _ _ _ cod)).
 pose(qb:=and_right _ _ _ qsize). pose(code0:=transitive _ _ _ _ qb(increasing 1150 G v)).
 pose(cc:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 gb)code0).
 pose(kids:=ArithmeticFusedOperandScene.extend G Q K N F T R budget v r n k C D u U(l 5)(l 1)(l 3)(l 0)(srt a)a av res geo cc gu left ltac:(field children)dn
 ltac:(apply and_intro;[exact da|eapply ArithmeticTypedSourceTransfer.numeric;[exact inc0|field source]])).
 pose(dc:=child G Q K N F T R budget v r j U B(Succ n)(Succ k)(xt C U)(xt D(l 5))(l 0)B b(l 2)(l 4)(l 6)
 res ih(ArithmeticBinaryConstructors.second_bound G TPi U B)kids fit cod right).
 pose(eqy:=and_left _ _ _ (and_right _ _ _ children)). pose(cap:=iterate 1200 v).
 pose(y0:=left_equality _ _ _ _ eqy(transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ op))
 (transitive _ _ _ _ (and_right _ _ _ sz)(height_monotone 1150 1200 ltac:(lia)G v)))).
 pose(D0:=ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ (and_left _ _ _ geo)(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 gu)code0)).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 gu)qb)).
 assert(numc:derives G(num Q c cv))by field source.
 pose(cb:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural[c;cv]0 numc))(and_left _ _ _ qsize)).
 assert(pay:derives G(Le(iterate 256 cap)(iterate 3413 v)))by(unfold cap;rewrite <-iterate_add;apply height_monotone;lia).
 assert(val:derives G(ArithmeticProjectedBinderWeakening.typed M n D(pi(l 5)(l 6))(srt c))).
 {eapply(ArithmeticProductEndpointTyping.product G M cap n D(l 5)(l 6)a av b bv c cv mm);
  [exact(transitive _ _ _ _ pay(and_left _ _ _ room))|exact(transitive _ _ _ _ pay(and_right _ _ _ room))|exact(transitive _ _ _ _ nn(increasing 1200 G v))|exact D0|exact y0|
  exact(transitive _ _ _ _ cb(increasing 1200 G v))|apply and_intro;assumption|apply and_intro;assumption| | | |].
  all:eapply ArithmeticTypedSourceTransfer.numeric;[exact inc0|field source]. }
 pose(back:=symmetry _ _ _ eqy);eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ val)];eqs.
Qed.

Definition link G K n k u X z d A:=(derives G(row K n k u X z d A)+derives G(Eq X A))%type.
Definition move_link G K n k u X z d A J f (m:mv G J f)(l:link G K n k u X z d A):
 link J(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f X)(rn f z)(rn f d)(rn f A).
Proof. destruct l as [rd|e];[left;lift m rd ArithmeticCapturedBinderRows.row_ren|right;exact(m _ e)]. Defined.
Lemma at_sort G K n k u X z d A c (mk:derives G(conditions K))(l:link G K n k u X z d A)(e:derives G(Eq X(srt c))):derives G(Eq(srt c)A).
Proof. destruct l as [rd|f];[exact(ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mk rd e)|exact(transitivity _ _ _ _ (symmetry _ _ _ e)f)]. Qed.

Lemma observed G Q K N F T R budget v r j n k C D u U B X x h y z d A a av b bv c cv
 (res:sup G Q K N F T R budget v r)(ih:children_at G Q K N F v r j U B)(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (source:derives G(src Q N j(Succ n)C U B X a av b bv c cv))(op:derives G(row K n k u(pi U B)x h y))(l:link G K n k u X z d A):
 derives G(ty(dst F T R)n D y A).
Proof.
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res). pose(eq0:=at_sort _ _ _ _ _ _ _ _ _ _ mk l(and_left _ _ _ source)).
 eapply(ArithmeticCapturedPairedBinders.one G K false n k u(pi U B)U B x h y _ mk(eq_reflexivity _ _)op).
 intros J f s m kids;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose(smaller:=children_up _ _ _ _ _ _ _ _ _ _ _ _ m ih).
 pose proof(m _ op)as whole;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in whole.
 pose proof(m _ eq0)as e;cbn[rename_formula]in e;rewrite ArithmeticArgumentPruning.unary_rename in e.
 pose(val:=at_children J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)
 (rn f j)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f U)(rn f B)(rn f X)(rn f x)(rn f h)(rn f y)s(rn f a)(rn f av)(rn f b)(rn f bv)(rn f c)(rn f cv)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)smaller ltac:(lift m geo ArithmeticFusedOperandScene.scene_ren)(m _ fit)
 ltac:(lift m source ArithmeticFusedPathDeclarationProductSource.fields_ren)whole kids).
 eapply ArithmeticFactTransport.transport;[|exact val];eqs.
Qed.

Theorem product G Q K N F T R budget v r j n k C D u U B X x h y z d A
 (res:sup G Q K N F T R budget v r)(ih:derives G(prior Q K N F v r(pi U B)))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)C(pi U B)X))(op:derives G(row K n k u(pi U B)x h y))(l:link G K n k u X z d A):
 derives G(ty(dst F T R)n D y A).
Proof.
 eapply(original G Q N j(Succ n)C U B X _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))(ArithmeticFusedPathDeclarationProductRanks.normal res)old).
 intros J f a av b bv c cv m source;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof(m _ ih)as smaller;rewrite ArithmeticFusedOperandQuery.prior_ren,ArithmeticBinaryConstructors.binary_rename in smaller.
 pose proof(m _ op)as whole;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in whole.
 exact(observed J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)
 (rn f j)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f U)(rn f B)(rn f X)(rn f x)(rn f h)(rn f y)(rn f z)(rn f d)(rn f A)a av b bv c cv
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)(inl smaller)ltac:(lift m geo ArithmeticFusedOperandScene.scene_ren)(m _ fit)
 source whole(move_link _ _ _ _ _ _ _ _ _ _ _ m l)).
Qed.

Theorem earlier G Q K N F T R budget v r j n k C D u U B X x h y z d A
 (res:sup G Q K N F T R budget v r)(ih:derives G(ArithmeticFusedOperandStamp.row Q K N F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le(Succ j)(low Q)))
 (old:derives G(obs Q N(Succ j)(Succ n)C(pi U B)X))(op:derives G(row K n k u(pi U B)x h y))(l:link G K n k u X z d A):
 derives G(ty(dst F T R)n D y A).
Proof.
 pose(occ0:=and_intro _ _ _ (and_left _ _ _ (and_left _ _ _ old))(and_right _ _ _ old)).
 eapply(ArithmeticFusedPathDeclarationProductSource.descend G Q N j(Succ n)C(pi U B)X U B _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))fit
 (ArithmeticFusedPathDeclarationProductRanks.normal res)(and_right _ _ _ (and_left _ _ _ old))occ0(eq_reflexivity G _)).
 intros J f a av b bv c cv m source;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof(m _ ih)as smaller;rewrite ArithmeticFusedOperandStamp.row_ren in smaller.
 pose proof(m _ op)as whole;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in whole.
 exact(observed J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)
 (rn f j)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f U)(rn f B)(rn f X)(rn f x)(rn f h)(rn f y)(rn f z)(rn f d)(rn f A)a av b bv c cv
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)(inr smaller)ltac:(lift m geo ArithmeticFusedOperandScene.scene_ren)(m _ (ArithmeticCallBounds.forget_successor _ _ _ fit))
 source whole(move_link _ _ _ _ _ _ _ _ _ _ _ m l)).
Qed.
End ArithmeticFusedOperandProduct.
Print Assumptions ArithmeticFusedOperandProduct.original.
Print Assumptions ArithmeticFusedOperandProduct.product.
Print Assumptions ArithmeticFusedOperandProduct.earlier.
