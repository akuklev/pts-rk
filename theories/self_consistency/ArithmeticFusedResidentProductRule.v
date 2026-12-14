(** The product branch of the destination sort induction. Invert the
    original successor stamp, project the actual read, then reapply the
    product rule using the original maximum certificate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFusedResidentStamp
 ArithmeticFusedResidentChildren ArithmeticFusedResidentOffset ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductSource
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductWindow ArithmeticRankedLookupInterfaces ArithmeticCapturedBinderRows
 ArithmeticCapturedPairedBinders ArithmeticProductEndpointTyping ArithmeticTypedSourceProductTyping ArithmeticFusedCalleeReadNormal ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticTypingOffsetParameters ArithmeticRankStampNodes ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticFactTransport
 ArithmeticTypingRowDescent ArithmeticTypedSourcePackets ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticProjectedBinderWeakening.
Module ArithmeticFusedResidentProductRule.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation source:=ArithmeticFusedPathDeclarationProductSource.fields. Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation rod:=ArithmeticFusedResidentStamp.row.
Local Abbreviation site:=ArithmeticFusedOperandScene.scene. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation wide v:=(iterate 2471 v).
Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac paid m h:=let t:=fresh in pose proof(m _ h)as t;cbn[rename_formula]in t;rewrite iterate_rename in t;exact t.
Local Opaque iterate.

Lemma children G Q K F T R v r j n k C D u U V X x h y ca av cb bv c cv l (M:=dst F T R)
 (rs:res G Q K M F T R(wide v)v r)(prev:derives G(rod Q M F v r j))(place:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(src:derives G(source Q M j(Succ n)C U V X ca av cb bv c cv))
 (op:derives G(row M n k u(pi U V)x h y))(proj:derives G(fields M false n k u U V x h y l))
 (script:derives G(Le h(iterate 2352 v)))(value:derives G(Le y(iterate 652 v))):derives G(ty M n D y X).
Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs). pose(qs:=ArithmeticFusedPathDeclarationProductRanks.qsize rs).
 pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid rs). pose(inc:=ArithmeticFusedPathDeclarationProductRanks.incl rs).
 assert(ou:derives G(obs Q M j(Succ n)C U(srt ca)))by(apply ArithmeticFusedPathDeclarationApplicationSource.together;field src).
 assert(ov:derives G(obs Q M j(Succ(Succ n))(xt C U)V(srt cb)))by(apply ArithmeticFusedPathDeclarationApplicationSource.together;field src).
 pose(orig:=and_left _ _ _ (and_left _ _ _ ou)). pose(qb:=and_right _ _ _ qs).
 pose(nd:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 orig)qb)).
 pose(ub:=ArithmeticFusedResidentOffset.bound G Q K M F T R(wide v)v r n k C D u rs place nd seed).
 pose(e:=and_left _ _ _ (and_right _ _ _ proj)). pose(pv:=left_equality _ _ _ _ e value).
 pose(times:=ArithmeticCapturedBinderRows.scripts G false h(l 3)(l 4)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ proj)))).
 pose(ranks:=ArithmeticFusedResidentChildren.both G Q K F T R v r j n k C D u U V ca av cb bv(l 0)(l 1)(l 2)(l 3)(l 4)(l 5)(l 6)
 rs prev place fit ou ov ltac:(field src)ltac:(field src)(transitive _ _ _ _ ub(height_monotone 21 1150 ltac:(lia)G v))pv
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ times))script)
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (and_right _ _ _ times))script)ltac:(field proj)ltac:(field proj)ltac:(field proj)).
 assert(whole_nf:derives G(ArithmeticHereditaryNormalSyntax.normal M n(pi(l 5)(l 6)))).
 {assert(ny:derives G(ArithmeticHereditaryNormalSyntax.normal M n y)).
  {eapply(ArithmeticFusedCalleeReadNormal.from_read G M M(iterate 652 v)n x h y mm mm);[rewrite <-iterate_add;eapply transitive with(t:=iterate 3413 v);[apply height_monotone;lia|exact(and_left _ _ _ room)]|
   rewrite <-iterate_add;eapply transitive with(t:=iterate 3413 v);[apply height_monotone;lia|exact(and_right _ _ _ room)]|exact(transitive _ _ _ _ nd(increasing 652 G v))|exact value|exact(and_right _ _ _ op)]. }
  eapply ArithmeticFactTransport.transport;[|exact ny];eqs. }
 pose(norm:=ArithmeticTypedSourceProductTyping.normal_children _ _ _ _ _ mm whole_nf).
 pose(db:=ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ (and_left _ _ _ place)(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 orig)
 (transitive _ _ _ _ qb(increasing 1150 G v)))).
 assert(nc:derives G(num Q c cv))by field src.
 pose(cb0:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural[c;cv]0 nc))(and_left _ _ _ qs)).
 assert(limit:derives G(Le(iterate 256(iterate 1200 v))(iterate 3413 v)))by(rewrite <-iterate_add;apply height_monotone;lia).
 assert(typed:derives G(ArithmeticProjectedBinderWeakening.typed M n D(pi(l 5)(l 6))(srt c))).
 {eapply(ArithmeticProductEndpointTyping.product G M(iterate 1200 v)n D(l 5)(l 6)ca av cb bv c cv mm
  (transitive _ _ _ _ limit(and_left _ _ _ room))(transitive _ _ _ _ limit(and_right _ _ _ room))(transitive _ _ _ _ nd(increasing 1200 G v))db
  (transitive _ _ _ _ pv(height_monotone 652 1200 ltac:(lia)G v))(transitive _ _ _ _ cb0(increasing 1200 G v))).
  - apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ ranks))|exact(and_left _ _ _ norm)].
  - apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ ranks))|exact(and_right _ _ _ norm)].
  - field(and_left _ _ _ ranks). - field(and_right _ _ _ ranks).
  - exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc nc).
  - eapply ArithmeticTypedSourceTransfer.numeric;[exact inc|field src]. }
 pose(ey:=symmetry _ _ _ e). pose(et:=symmetry _ _ _ (and_left _ _ _ src)).
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ typed)];eqs.
Qed.

Lemma at_source G Q K F T R v r j n k C D u U V X x h y ca av cb bv c cv (M:=dst F T R)
 (rs:res G Q K M F T R(wide v)v r)(prev:derives G(rod Q M F v r j))(place:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(src:derives G(source Q M j(Succ n)C U V X ca av cb bv c cv))
 (op:derives G(row M n k u(pi U V)x h y))(script:derives G(Le h(iterate 2352 v)))(value:derives G(Le y(iterate 652 v))):derives G(ty M n D y X).
Proof.
 eapply(ArithmeticCapturedPairedBinders.one G M false n k u(pi U V)U V x h y _ (ArithmeticFusedPathDeclarationProductRanks.normal rs)(eq_reflexivity _ _)op).
 intros J g l m proj;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)as later;rewrite iterate_rename in later.
 pose proof(m _ op)as row1;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in row1.
 exact(children J(rename_parameters g Q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g v)(rr g r)(rn g j)(rn g n)(rn g k)
 (rn g C)(rn g D)(rn g u)(rn g U)(rn g V)(rn g X)(rn g x)(rn g h)(rn g y)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g c)(rn g cv)l
 later ltac:(lift m prev ArithmeticFusedResidentStamp.row_ren)ltac:(lift m place ArithmeticFusedOperandScene.scene_ren)(m _ fit)
 ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(lift m src ArithmeticFusedPathDeclarationProductSource.fields_ren)
 row1 proj ltac:(paid m script)ltac:(paid m value)).
Qed.
Theorem earlier G Q K F T R v r j n k C D u U V X x h y (M:=dst F T R)
 (rs:res G Q K M F T R(wide v)v r)(prev:derives G(rod Q M F v r j))(place:derives G(site Q F v r n k C D u))(fit:derives G(Le(Succ j)(low Q)))
 (seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(obs Q M(Succ j)(Succ n)C(pi U V)X))
 (op:derives G(row M n k u(pi U V)x h y))(script:derives G(Le h(iterate 2352 v)))(value:derives G(Le y(iterate 652 v))):derives G(ty M n D y X).
Proof.
 pose(occur:=and_intro _ _ _ (and_left _ _ _ (and_left _ _ _ old))(and_right _ _ _ old)).
 eapply(ArithmeticFusedPathDeclarationProductSource.descend G Q M j(Succ n)C(pi U V)X U V _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs))
 fit(ArithmeticFusedPathDeclarationProductRanks.normal rs)(and_right _ _ _ (and_left _ _ _ old))occur(eq_reflexivity _ _)).
 intros J g a i b j0 c cv m src;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)as later;rewrite iterate_rename in later.
 pose proof(m _ op)as row1;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in row1.
 exact(at_source J(rename_parameters g Q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g v)(rr g r)(rn g j)(rn g n)(rn g k)
 (rn g C)(rn g D)(rn g u)(rn g U)(rn g V)(rn g X)(rn g x)(rn g h)(rn g y)a i b j0 c cv later
 ltac:(lift m prev ArithmeticFusedResidentStamp.row_ren)ltac:(lift m place ArithmeticFusedOperandScene.scene_ren)
 (m _ (ArithmeticCallBounds.forget_successor _ _ _ fit))ltac:(lift m seed ArithmeticTypedEnvironmentSyntax.typing_rename)src row1 ltac:(paid m script)ltac:(paid m value)).
Qed.
End ArithmeticFusedResidentProductRule.
Print Assumptions ArithmeticFusedResidentProductRule.earlier.
