(** Carry a counted read through simultaneous normalization of the operand
    and body of its substitution. The two compact reads determine the prefix
    count independently of the charts holding the substituted terms. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticTermTowerBounds ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticFusedNormalFork ArithmeticFusedCountedObserver ArithmeticFusedFixedStandardRead ArithmeticFusedInterchangePrice ArithmeticFusedInterchangedRead
 ArithmeticSourceSubstitutionPrefixModels ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedSymbolicReadSubstitution ArithmeticStandardChainSyntax
 ArithmeticStandardProgram ArithmeticReadbackCommonChain ArithmeticUniformSubstitutionReadback ArithmeticNeutralRawResult ArithmeticFusedZeroBinderPrice
 ArithmeticReadbackScopeBounds ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticProjectedRawInput ArithmeticFusedScopedRaw ArithmeticModelCarrier
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDomainSyntax
 ArithmeticFusedCalleeReceipt ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticClauseFormula.
Module ArithmeticFusedCopiedFactorRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation bundle:=ArithmeticSourceSubstitutionPrefixModels.data. Local Abbreviation cost:=ArithmeticSourceSubstitutionPrefixModels.limit.
Local Abbreviation site:=ArithmeticSourceSubstitutionPrefixModels.site. Local Abbreviation packet:=ArithmeticFusedCountedObserver.packet.
Local Abbreviation receipt:=ArithmeticFusedFixedStandardRead.receipt. Local Abbreviation priced:=ArithmeticFusedCalleeReceipt.priced.
Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation bounds:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation upsc:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation orig W R:=(model W R(Succ W)). Local Abbreviation sub W R a t y:=(fact R(Succ W)Substitute[Zero;a;t;y]).
Local Ltac fee m h:=let t:=fresh in pose proof(m _ h)as t;cbn[rename_formula]in t;rewrite iterate_rename in t;exact t.
Local Opaque iterate.
Lemma at_data G K M s v B c z (mm:derives G(conditions M))(room:derives G(fund v M))(small:derives G(bounds K(iterate 1150 v)))
 (input:derives G(bundle K s))(initial:derives G(packet B(s 4)(s 9)c z))(scope:sc G(s 4)(s 10))
 (nn:derives G(Le(s 4)(iterate 2352 v)))(tt:derives G(Le(s 9)(iterate 2352 v)))(cc:derives G(Le c(iterate 2352 v)))
 (zz:derives G(Le z(iterate 2352 v)))(yy:derives G(Le(s 10)(iterate 2352 v))):derives G(receipt M(iterate 3054 v)(s 4)(s 10)z).
Proof.
 assert(left:derives G(read K(s 4)(s 5)(s 12)(s 6)))by field input.
 assert(right:derives G(read K(Succ(s 4))(s 7)(s 11)(s 8)))by field input.
 pose(pay:=ArithmeticFusedInterchangePrice.prefix G v K(s 11)(s 12)(and_left _ _ _ small)(and_right _ _ _ small)
 (transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 right)(and_right _ _ _ small))
 (transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 left)(and_right _ _ _ small))).
 assert(limit:derives G(Le(cost K s)(iterate 2352 v)))by(eapply transitive;[exact pay|apply height_monotone;lia]).
 eapply(ArithmeticFusedSymbolicReadSubstitution.fresh G(site K s));intros J f R N H S0 m tables.
 rewrite ArithmeticSourceSubstitutionPrefixModels.site_ren in tables.
 pose(K1:=rename_parameters f K). pose(s1:=ren f s).
 pose(path0:=ArithmeticSourceSubstitutionPrefixModels.with_common J K1 s1 R N H S0 ltac:(lift m input ArithmeticSourceSubstitutionPrefixModels.data_ren)tables).
 eapply ex_elim;[exact(and_right _ _ _ path0)|].
 match goal with |-derives (?V::?D) _=>pose(next:=ArithmeticSourceModelWitnesses.under_binder J V);pose(path1:=here D V);pose(L:=V::D)end.
 pose(both:=join _ _ _ _ _ m next). pose(fg:=fun i=>S(f i)). pose(w:=rn fg v). pose(P:=rename_parameters fg M).
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticFusedFixedStandardRead.receipt_ren,iterate_rename.
 pose proof(next _ tables)as models;rewrite ArithmeticStandardChainSyntax.common_rename in models.
 pose(sm:=height_monotone 3054 3413 ltac:(lia)L w). pose proof(both _ room)as large;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in large.
 pose proof(m _ limit)as lim;cbn[rename_formula]in lim;rewrite ArithmeticSourceSubstitutionPrefixModels.limit_ren,iterate_rename in lim.
 pose proof(next _ lim)as hi;cbn[rename_formula]in hi;rewrite iterate_rename,rename_term_comp in hi.
 change 3054 with (2352+702);rewrite iterate_add.
 eapply(ArithmeticFusedNormalFork.along L P(iterate 702 w)(rn fg B) _ _ _ _ _ _ _ _ (rn fg(s 4))(rn fg(s 9))(rn fg c)(rn fg z)(Var 0)(rn fg(s 10)));
 [lift both mm conditions_rename|lift both initial ArithmeticFusedCountedObserver.packet_ren|exact models| |exact(upsc _ _ _ _ _ both scope)| | |].
 - pose proof(and_right _ _ _ path1)as edge.
   change(derives L(ArithmeticStandardProgram.fact(rn S(site K1 s1))(rn S S0)(rn S(rn f(s 4)))(rn S(rn f(s 9)))(Var 0)(rn S(rn f(s 10)))) )in edge.
   rewrite !rename_term_comp in edge;exact edge.
 - unfold ArithmeticFusedFixedStandardRead.fields;rewrite <-iterate_add.
   repeat first[solve[fee both nn]|solve[fee both tt]|solve[fee both cc]|solve[fee both zz]|solve[fee both yy]|solve[eapply transitive;[exact(and_left _ _ _ path1)|exact hi]]|apply and_intro].
 - rewrite <-iterate_add;exact(transitive _ _ _ _ sm(and_left _ _ _ large)).
 - rewrite <-iterate_add;exact(transitive _ _ _ _ sm(and_right _ _ _ large)).
Qed.
Lemma with_raw G M w n a t y z (copy:derives G(sub(syntax_bound M)(syntax_table M)a t y))(yy:derives G(Le y w))
 (rd:derives G(receipt M w n y z)):derives G(priced M w n a t z).
Proof.
 unfold receipt,ArithmeticFusedFixedStandardRead.receipt in rd;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact rd];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?D) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G w F);pose(J:=F::D);pose(r:=here D F)end.
 rewrite ArithmeticFusedCalleeReceipt.priced_ren.
 eapply(ArithmeticFusedCalleeReceipt.pack J(up_parameters 1 M)(ArithmeticClauseFormula.up 1 w)(ArithmeticClauseFormula.up 1 n)(ArithmeticClauseFormula.up 1 a)(ArithmeticClauseFormula.up 1 t)(ArithmeticClauseFormula.up 1 z)(ArithmeticClauseFormula.up 1 y)(Var 0)).
 - exact(m _ yy).
 - apply under,ArithmeticClauseAssignments.variable_bound;lia.
 - apply and_intro;[lift m copy fact_rename|exact r].
Qed.
Definition read_scope G K M v n t h z (out:bool)(mk:derives G(conditions K))(mm:derives G(conditions M))
 (small:derives G(bounds K(iterate 1150 v)))(room:derives G(fund v M))(r:derives G(read K n t h z)):sc G n(if out then z else t).
Proof.
 exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|].
 eapply(ArithmeticReadbackScopes.scoped G ArithmeticReadbackScopeSyntax.NormalRead out);
 [|exact(original_model _ _ mk)|exact(original_model _ _ mm)|exact(normal_model _ _ mk)|exact r].
 eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticReadbackScopeBounds.limit_subst eq_refl G(syntax_bound K)(normal_bound K)(iterate 1150 v)(and_left _ _ _ small)(and_right _ _ _ small))|].
 eapply transitive with(t:=iterate 3413 v);[rewrite <-iterate_add;apply height_monotone;vm_compute;lia|exact(and_left _ _ _ room)].
Defined.

Lemma at_value G K M W R v n a an da t T dt old y z B c
 (mk:derives G(conditions K))(mm:derives G(conditions M))(room:derives G(fund v M))(small:derives G(bounds K(iterate 1150 v)))
 (arg:derives G(read K n a da an))(body:derives G(read K(Succ n)t dt T))(mr:derives G(orig W R))(old_sub:derives G(sub W R a t old))
 (initial:derives G(packet B n old c z))(tt:derives G(Le old(iterate 2352 v)))(cc:derives G(Le c(iterate 2352 v)))(zz:derives G(Le z(iterate 2352 v)))
 (value:ArithmeticProjectedRawInput.value G(iterate 1150 v)n Zero an T y):derives G(priced M(iterate 3054 v)n an T z).
Proof.
 destruct value as [Y my sy scoped yy].
 assert(limit:derives G(Le(iterate 153(iterate 1150 v))(iterate 2352 v)))by(rewrite <-iterate_add;apply height_monotone;lia).
 pose(yfit:=transitive _ _ _ _ yy limit).
 assert(paid:derives G(Le(iterate 2352 v)(syntax_bound M)))by(eapply transitive;[apply(height_monotone _ 3413);lia|exact(and_left _ _ _ room)]).
 pose(copy:=ArithmeticModelCarrier.original_fact G _ _ _ _ Substitute _ (transitive _ _ _ _ limit paid)my(original_model _ _ mm)sy).
 pose(s:=ArithmeticFusedInterchangedRead.slots W R M n a an t T old y dt da).
 assert(input:derives G(bundle K s))by(unfold bundle,ArithmeticSourceSubstitutionPrefixModels.data;repeat first[exact mk|exact mr|exact old_sub|exact(original_model _ _ mm)|exact copy|exact body|exact arg|apply and_intro]).
 pose(nn:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0 arg)(and_right _ _ _ small)).
 pose(rd:=at_data G K M s v B c z mm room small input initial scoped (transitive _ _ _ _ nn(height_monotone 1150 2352 ltac:(lia)G v))tt cc zz yfit).
 exact(with_raw G M(iterate 3054 v)n an T y z copy(transitive _ _ _ _ yfit(height_monotone 2352 3054 ltac:(lia)G v))rd).
Qed.
Theorem at_reads G K M W R v n a an da t T dt old z B c
 (mk:derives G(conditions K))(mm:derives G(conditions M))(room:derives G(fund v M))(small:derives G(bounds K(iterate 1150 v)))
 (arg:derives G(read K n a da an))(body:derives G(read K(Succ n)t dt T))(mr:derives G(orig W R))(old_sub:derives G(sub W R a t old))
 (initial:derives G(packet B n old c z))(cc:derives G(Le c(iterate 2352 v)))(zz:derives G(Le z(iterate 2352 v))):derives G(priced M(iterate 3054 v)n an T z).
Proof.
 pose(b:=iterate 1150 v). pose(sz:=and_right _ _ _ small).
 pose(ax:=fun i=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i arg)sz).
 pose(bx:=fun i=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i body)sz).
 pose(sa:=fun out=>read_scope G K M v n a da an out mk mm small room arg).
 pose(st:=fun out=>read_scope G K M v(Succ n)t dt T out mk mm small room body).
 pose(old_bound:=ArithmeticFusedScopedRaw.bound G b n Zero a t old W R mr old_sub(sa false)(st false)(zero _ _)(ax 0)(ax 1)(bx 1)).
 assert(tt:derives G(Le old(iterate 2352 v)))by(eapply transitive;[exact old_bound|unfold b;rewrite <-iterate_add;apply height_monotone;lia]).
 eapply(ArithmeticProjectedRawInput.observe G b n Zero an T _ (sa true)(st true)(zero _ _)(ax 0)(ax 3)(bx 3)).
 intros J f y m val;unfold b in val;rewrite iterate_rename in val.
 rewrite ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename.
 pose proof(m _ small)as size;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in size.
 eapply(at_value J(rename_parameters f K)(rename_parameters f M)(rn f W)(rn f R)(rn f v)(rn f n)(rn f a)(rn f an)(rn f da)(rn f t)(rn f T)(rn f dt)(rn f old)y(rn f z)(rn f B)(rn f c));
 [lift m mk conditions_rename|lift m mm conditions_rename|lift m room ArithmeticFusedPathDeclarationSquarePrice.radius_ren|exact size|
 lift m arg ArithmeticTypedSourcePackets.read_rename|lift m body ArithmeticTypedSourcePackets.read_rename|lift m mr model_rename|lift m old_sub fact_rename|
 lift m initial ArithmeticFusedCountedObserver.packet_ren|fee m tt|fee m cc|fee m zz|exact val].
Qed.
End ArithmeticFusedCopiedFactorRead.
Print Assumptions ArithmeticFusedCopiedFactorRead.at_data.
Print Assumptions ArithmeticFusedCopiedFactorRead.at_reads.
