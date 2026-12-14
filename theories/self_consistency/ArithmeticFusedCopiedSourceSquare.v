(** Construct the two substitutions of the original application classifier
    from its own typing and the compact product and argument rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTermTowerBounds
 ArithmeticFusedCopiedBetaFactors ArithmeticFusedCopiedFactorRead ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationSquare
 ArithmeticFusedCalleeReceipt ArithmeticCapturedBinderRows ArithmeticTypedEnvironmentSyntax ArithmeticProjectedRawInput ArithmeticAuxiliaryScope ArithmeticScopeCarrier
 ArithmeticSuperdevelopmentSubstitutionHeight ArithmeticNeutralScopeInputs ArithmeticSourceSubstitutionReadbackPrice ArithmeticDiscreteOrder ArithmeticSourceModelWitnesses.
Module ArithmeticFusedCopiedSourceSquare.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation priced:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation bounds:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation upsc:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation orig W R:=(model W R(Succ W)). Local Abbreviation fact0 M op xs:=(fact(syntax_table M)(Succ(syntax_bound M))op xs).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac fee m h:=let l:=fresh in pose proof(m _ h)as l;cbn[rename_formula]in l;rewrite iterate_rename in l;exact l.
Local Opaque iterate.
Definition witnessed G W R op xs (m:derives G(orig W R))(s:derives G(fact R(Succ W)op xs)):ArithmeticFusedPathDeclarationSquareRows.witness G op xs.
Proof. exists W,R;split;assumption. Defined.
Lemma at_total G Q K M W R v n k u a B s ar br ur total h X rawX d z an da C dc
 (mq:derives G(conditions Q))(mk:derives G(conditions K))(mm:derives G(conditions M))(small:derives G(bounds K(iterate 1150 v)))(room:derives G(fund v M))
 (cut:derives G(Le k n))(sa:sc G(Succ n)a)(sb:sc G(Succ(Succ n))B)(su:sc G n u)
 (before:derives G(fact0 Q Substitute[Zero;a;B;s]))(source:derives G(read Q(Succ n)s h X))(mr:derives G(orig W R))(next:derives G(fact R(Succ W)Substitute[k;u;s;total]))
 (shift:derives G(fact0 K Shift[Zero;u;ur]))(arg:derives G(row K n k u a ar da an))(cod:derives G(row K(Succ n)(Succ k)ur B br dc C))
 (cls:derives G(row K n k u X rawX d z))(hh:derives G(Le h(iterate 1500 v))):derives G(priced M(iterate 3054 v)n an C z).
Proof.
 pose(q:=fun op xs=>witnessed G(syntax_bound Q)(syntax_table Q)op xs(original_model _ _ mq)).
 pose(p:=fun op xs=>witnessed G(syntax_bound K)(syntax_table K)op xs(original_model _ _ mk)).
 eapply(ArithmeticFusedPathDeclarationSquareRows.collect G n k u a B s ar br ur total _ cut sb sa su(q _ _ before)(witnessed _ _ _ _ _ mr next)
 (p _ _ shift)(p _ _ (and_left _ _ _ cod))(p _ _ (and_left _ _ _ arg))).
 intros J f V S0 m square;rewrite ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename.
 pose proof(m _ small)as sz;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in sz.
 eapply(ArithmeticFusedCopiedBetaFactors.classifier J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f M)V S0(rn f v)(rn f n)(rn f k)(rn f u)(rn f a)(rn f B)(rn f s)(rn f ar)(rn f br)(rn f ur)(rn f total)(rn f h)(rn f X)(rn f rawX)(rn f d)(rn f z)(rn f an)(rn f da)(rn f C)(rn f dc));
 [lift m mq conditions_rename|lift m mk conditions_rename|lift m mm conditions_rename|exact sz|lift m room ArithmeticFusedPathDeclarationSquarePrice.radius_ren|exact square|lift m source ArithmeticTypedSourcePackets.read_rename|
 lift m (and_left _ _ _ cls) fact_rename|lift m (and_right _ _ _ cls) ArithmeticTypedSourcePackets.read_rename|lift m (and_right _ _ _ arg) ArithmeticTypedSourcePackets.read_rename|
 lift m (and_right _ _ _ cod) ArithmeticTypedSourcePackets.read_rename|fee m hh].
Qed.
Theorem at_source G Q K M v n k u a B s ar br ur h X rawX d z an da C dc D T g
 (mq:derives G(conditions Q))(mk:derives G(conditions K))(mm:derives G(conditions M))(qs:derives G(bounds Q v))(small:derives G(bounds K(iterate 1150 v)))(room:derives G(fund v M))
 (cut:derives G(Le k n))(nu:derives G(nf M n u))(ta:derives G(ty Q(Succ n)D a T))
 (cb:derives G(ty Q(Succ(Succ n))(binary GExtend D T)B (unary TSort g)))
 (before:derives G(fact0 Q Substitute[Zero;a;B;s]))(source:derives G(read Q(Succ n)s h X))(shift:derives G(fact0 K Shift[Zero;u;ur]))
 (arg:derives G(row K n k u a ar da an))(cod:derives G(row K(Succ n)(Succ k)ur B br dc C))(cls:derives G(row K n k u X rawX d z)):
 derives G(priced M(iterate 3054 v)n an C z).
Proof.
 pose(E:=iterate 1150 v). pose(cover:=ArithmeticNeutralScopeInputs.source G Q M v(and_left _ _ _ qs)(and_right _ _ _ qs)(and_left _ _ _ room)).
 pose(sa:=ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mm cover ta).
 pose(sb:=ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mm cover cb).
 pose(nn:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0(and_right _ _ _ arg))(and_right _ _ _ small)).
 pose(uu:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;u;a;ar]1(and_left _ _ _ arg)))(and_left _ _ _ small)).
 assert(su:sc G n u).
 {exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|].
  eapply(ArithmeticAuxiliaryScope.normal_scope G true _ _ _ _ _ _ n u(reflexive _ _)(original_model _ _ mm)(original_model _ _ mm)(normal_model _ _ mm)nu).
  eapply(ArithmeticScopeCarrier.head_bound G E);[|exact nn|exact uu].
  eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.scope|unfold E;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);lia|exact(and_left _ _ _ room)]]. }
 pose(bound:=fun i=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i source)(and_right _ _ _ qs)).
 assert(qs1:derives G(bounds Q E))by(apply and_intro;eapply transitive;[exact(and_left _ _ _ qs)|apply increasing|exact(and_right _ _ _ qs)|apply increasing]).
 pose(ss:=ArithmeticFusedCopiedFactorRead.read_scope G Q M v(Succ n)s h X false mq mm qs1 room source).
 eapply(ArithmeticProjectedRawInput.observe G E n k u s _ su ss cut nn uu(transitive _ _ _ _ (bound 1)(increasing 1150 G v))).
 intros J f total m [R mr next scope0 price];rewrite ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename.
 pose proof(m _ small)as sz;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in sz.
 eapply(at_total J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f M)_ R(rn f v)(rn f n)(rn f k)(rn f u)(rn f a)(rn f B)(rn f s)(rn f ar)(rn f br)(rn f ur)total(rn f h)(rn f X)(rn f rawX)(rn f d)(rn f z)(rn f an)(rn f da)(rn f C)(rn f dc));
 [lift m mq conditions_rename|lift m mk conditions_rename|lift m mm conditions_rename|exact sz|lift m room ArithmeticFusedPathDeclarationSquarePrice.radius_ren|exact(m _ cut)|
 exact(upsc _ _ _ _ _ m sa)|exact(upsc _ _ _ _ _ m sb)|exact(upsc _ _ _ _ _ m su)|lift m before fact_rename|lift m source ArithmeticTypedSourcePackets.read_rename|
 exact mr|exact next|lift m shift fact_rename|lift m arg ArithmeticCapturedBinderRows.row_ren|lift m cod ArithmeticCapturedBinderRows.row_ren|lift m cls ArithmeticCapturedBinderRows.row_ren|
 eapply transitive;[exact(m _ (bound 2))|apply increasing]].
Qed.
End ArithmeticFusedCopiedSourceSquare.
Print Assumptions ArithmeticFusedCopiedSourceSquare.at_source.
