(** Resolve a variable of arbitrary dependent type under operand binders.
    Its two reads are in the compact checker. Lookup is inverted in the
    original source typing table before using the retained declaration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets ArithmeticTypingContext
 ArithmeticFusedOperandDeclarationMaps ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationVariableRank
 ArithmeticFusedPathDeclarationVariableChild ArithmeticFusedPathDeclarationChildLookup ArithmeticFusedPathDeclarationGap ArithmeticFusedPathDeclarationSelected
 ArithmeticFusedPathDeclarationOlderMap ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedSymbolicDeclarationOrigin ArithmeticFusedSymbolicDeclarationMap
 ArithmeticFusedSymbolicDeclarationPackage ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicFreshLookup ArithmeticFusedSymbolicTargetWindow ArithmeticCapturedBinderRows ArithmeticFactTransport
 ArithmeticFusedSymbolicVariableSource ArithmeticFusedSymbolicVariableTarget ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticDiscreteOrder
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticRankStampNodes ArithmeticArgumentPruning ArithmeticParallelPassObservation ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
Module ArithmeticFusedOperandVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation var:=(unary TVar).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation get Q C k X:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;X]).
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation maps:=ArithmeticFusedOperandDeclarationMaps.maps. Local Abbreviation below:=ArithmeticFusedSymbolicDeclarationMap.mapped.
Local Abbreviation older:=ArithmeticFusedPathDeclarationOlderMap.tracked.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma below_lookup G Q F T R budget r n k u C D i X x h V (M:=dst F T R)
 (ready:derives G(cfg Q F T R budget r))(map0:derives G(below Q F n k u C D))
 (room:derives G(Le n(ArithmeticTypingOffsetParameters.amount F)))(before:derives G(Le(Succ i)k))(lookup:derives G(get Q C i X))(classifier:derives G(row M n k u X x h V)):
 derives G(get M D i V).
Proof.
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 pose(pack:=ArithmeticFusedSymbolicDeclarationMap.at_index _ _ _ _ _ _ _ _ _ _ map0 before lookup).
 eapply ArithmeticFusedSymbolicDeclarationPackage.open0;[exact pack|];intros J f w m pt;rewrite fact_rename.
 pose proof(m _ (and_left _ _ _ alloc))as mf;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mf.
 pose proof(m _ classifier)as rd;rewrite ArithmeticCapturedBinderRows.row_ren in rd.
 pose(loc:=and_left _ _ _ pt). pose(d:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ loc))).
 pose(eq0:=ArithmeticFusedSymbolicDeclarationOrigin.read J(Oren f F)w(w 7)(rn f n)(rn f k)(rn f u)(rn f X)(w 8)(rn f x)(rn f h)(rn f V)mf(transitive _ _ _ _ d(m _ room))loc rd).
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ pt)];eqs.
Qed.

Lemma older_lookup G Q F T R budget r n k u C D i X x h y (M:=dst F T R)
 (ready:derives G(cfg Q F T R budget r))(map0:derives G(older Q F(r 0)k C D))(formed:derives G(wf M n D))
 (above:derives G(Le k i))(lk:derives G(get Q C(Succ i)X))(obs:derives G(row M n k u X x h y)):derives G(get M D i y).
Proof.
 pose(boxed:=ArithmeticFusedPathDeclarationOlderMap.at_lookup _ _ _ _ _ _ _ _ _ map0 above lk).
 pose(ib:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[C;Succ i;X]1 lk)).
 pose(jb:=transitive _ _ _ _ above(ArithmeticCallBounds.forget_successor _ _ _ ib)).
 pose(room:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ ready jb)).
 eapply ArithmeticFusedPathDeclarationOlderMap.open0;[exact boxed|];intros J f a V m w;rewrite fact_rename.
 pose proof(m _ ready)as rd;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rd.
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))).
 pose proof(m _ formed)as fw;unfold wf in fw;rewrite ArithmeticNormalizedFacts.fact_rename in fw.
 pose proof(m _ obs)as cc;rewrite ArithmeticCapturedBinderRows.row_ren in cc.
 pose(Z:=rename_parameters f M). pose(mm:=and_left _ _ _ (and_right _ _ _ rd)).
 pose(sc:=and_left _ _ _ w). pose(first:=and_left _ _ _ (and_right _ _ _ w)).
 pose(last:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ w))). pose(get0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ w))).
 pose(eq:=ArithmeticFusedPathDeclarationGap.cancel J(Oren f F)(rn f(r 0))(rn f k)a V(rn f X)(syntax_bound Z)(syntax_table Z)(rn f u)(rn f x)
 mf(original_model _ _ mm)(m _ room)sc first last(and_left _ _ _ cc)).
 assert(read0:derives J(ArithmeticTypedSourcePackets.read Z(rn f n)V(rn f h)(rn f y)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ cc)];eqs).
 pose(end0:=ArithmeticFusedSymbolicDeclarationRead.identity J Z(rn f n)(rn f D)(rn f i)V(rn f h)(rn f y)mm fw get0 read0).
 eapply ArithmeticFactTransport.transport;[|exact get0];eqs.
Qed.

Definition targets G Q F T R budget r n k u C D V a X x h y z d A (M:=dst F T R)
 (rd:derives G(cfg Q F T R budget r))(incl:derives G(inc Q M))(lim:derives G(Le n(ArithmeticTypingOffsetParameters.amount F)))
 (dep:derives G(depth(r 0)k n))(pt:derives G(point Q F r n k C D u V))(map0:derives G(maps Q F r n k C D u))
 (old:derives G(ty Q(Succ n)C(var a)X))(classifier:derives G(row M n k u X z d A)):
 ArithmeticFusedSymbolicVariableTarget.obligations G M M n C k u a X x h y D A.
Proof.
 intros J f mode i b m data.
 pose proof(m _ rd)as cfg1;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in cfg1.
 pose proof(m _ map0)as decl;rewrite ArithmeticFusedOperandDeclarationMaps.maps_ren in decl.
 pose proof(m _ old)as typed;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in typed.
 pose proof(m _ classifier)as cls;rewrite ArithmeticCapturedBinderRows.row_ren in cls.
 pose proof(m _ pt)as point1;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in point1.
 pose(mm:=and_left _ _ _ (and_right _ _ _ cfg1)). pose(mq:=and_left _ _ _ cfg1).
 pose(formed:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ point1)))).
 pose(idx:=ArithmeticFusedSymbolicVariableSource.index mode i(rn f k)).
 pose(lk:=ArithmeticFusedPathDeclarationVariableRank.lookup J(rename_parameters f Q)(rename_parameters f M)(Succ(rn f n))(rn f C)(rn f a)(rn f X)idx mq mm
  ltac:(lift m incl ArithmeticTypedSourceTransfer.includes_rename)typed(and_left _ _ _ data)).
 destruct mode.
 - eapply(below_lookup J(rename_parameters f Q)(Oren f F)(rn f T)(rn f R)(rn f budget)(rr f r)(rn f n)(rn f k)(rn f u)(rn f C)(rn f D)i(rn f X)(rn f z)(rn f d)(rn f A));[exact cfg1|exact(and_left _ _ _ decl)|exact(m _ lim)|field data|exact lk|exact cls].
 - eapply(ArithmeticFusedPathDeclarationChildLookup.at_point J(rename_parameters f Q)(Oren f F)(rn f T)(rn f R)(rn f budget)(rr f r)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f V)(rn f X)(rn f z)(rn f d)(rn f A));[exact cfg1|exact(m _ dep)|exact point1|exact(and_left _ _ _ (and_right _ _ _ decl))|exact lk|exact cls].
 - eapply(older_lookup J(rename_parameters f Q)(Oren f F)(rn f T)(rn f R)(rn f budget)(rr f r)(rn f n)(rn f k)(rn f u)(rn f C)(rn f D)i(rn f X)(rn f z)(rn f d)(rn f A));[exact cfg1|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ decl)))|exact formed|field data|exact lk|exact cls].
Qed.

Theorem variable G Q K N F T R budget v r n k C D u V name X x h y z d A (M:=dst F T R)
 (res:sup G Q K N F T R budget v r)(window:derives G(win(ceil v)C D))(dep:derives G(depth(r 0)k n))
 (pt:derives G(point Q F r n k C D u V))(decl:derives G(maps Q F r n k C D u))
 (old:derives G(ty Q(Succ n)C(var name)X))(subject:derives G(row K n k u(var name)x h y))(classifier:derives G(row K n k u X z d A)):
 derives G(ty M n D y A).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready res). pose(mm:=and_left _ _ _ (and_right _ _ _ rd)). pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res).
 pose(incQ:=ArithmeticFusedPathDeclarationProductRanks.incl res). pose(sz:=ArithmeticFusedPathDeclarationProductRanks.ksize res).
 pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid res). pose(qv:=ArithmeticFusedPathDeclarationProductRanks.qsize res).
 pose(cap:=iterate 1200 v). pose(fit:=height_monotone 1150 3413 ltac:(lia)G v).
 assert(incK:derives G(inc K M)).
 {apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mk)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mm)|apply and_intro]];
  eapply transitive;[exact(and_left _ _ _ sz)|exact(transitive _ _ _ _ fit(and_left _ _ _ room))|exact(and_right _ _ _ sz)|exact(transitive _ _ _ _ fit(and_right _ _ _ room))]. }
 pose(joint:=ArithmeticTypedSourceTransfer.joint _ _ mm).
 assert(self:derives G(inc M M))by(apply and_intro;[exact joint|apply and_intro;[exact joint|apply and_intro;apply reflexive]]).
 pose(formed:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)(and_right _ _ _ qv))).
 pose(C0:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 old)(transitive _ _ _ _ (and_right _ _ _ qv)(increasing 1150 G v))).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd))).
 pose(pay:=ArithmeticFusedPathDeclarationProductRanks.credit res).
 pose(n0:=transitive _ _ _ _ nn(increasing 1200 G v)).
 pose(limit:=transitive _ _ _ _ n0(transitive _ _ _ _ pay(transitive _ _ _ _ (increasing 347 G budget)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ alloc)))))).
 pose(bound:=transitive _ _ _ _ (and_right _ _ _ sz)(height_monotone 1150 1200 ltac:(lia)G v)).
 pose(s0:=ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ incK subject). pose(c0:=ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ incK classifier).
 exact(ArithmeticFusedPathDeclarationVariableChild.physical_at G M M cap n C k u(var name)name X x h y D A mm mm self
 (ArithmeticFusedPathDeclarationVariableChild.room G M v cap room(reflexive _ _))n0(ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ window C0)
 (transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ classifier))bound)
 (transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ subject))bound)
 (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ dep)formed(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing _ incQ old)
 s0(eq_reflexivity _ _)(targets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rd incQ limit dep pt decl old c0)).
Qed.
End ArithmeticFusedOperandVariable.
Print Assumptions ArithmeticFusedOperandVariable.variable.
