(** In a copied beta whose callee selects argument zero, the parent's two
    bounded queries follow directly from the right child's recursive result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticHereditaryNormalSetup
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopySweepRows
 ArithmeticFusedOccurrenceCopyTree ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticLiftedPassStorage ArithmeticStampCopyProgram
 ArithmeticDevelopedRetainedCallerProduct ArithmeticDevelopedProductEndpointQuery ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticFusedPathDeclarationProductRanks
 ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedOperandStamp ArithmeticTypingRowDescent ArithmeticFusedOperandScene ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax
 ArithmeticDevelopedSelectedCallerIdentity ArithmeticDevelopedSelectedQueryReturn ArithmeticDevelopedNestedArgumentPrice ArithmeticDevelopedRegisteredBeta
 ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedEndpointPriceQuery ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedRegisteredLeafCallee
 ArithmeticDevelopedCertifiedShift ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSelectedIndexedQuery ArithmeticDevelopedSourcePolicy ArithmeticDevelopedDeclarationPolicy
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticLiftedPassConstructors ArithmeticDevelopedRegisteredChildren.
Module ArithmeticDevelopedSelectedBetaQueries.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation src:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation ep:=ArithmeticDevelopedEndpointPriceQuery.query. Local Abbreviation sweep:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation keep:=ArithmeticFusedOccurrenceCopySweepCode.keeps.
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation stamp:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation pass:=ArithmeticLiftedPassCases.observations. Local Abbreviation box:=ArithmeticDevelopedNestedArgumentPrice.box. Local Abbreviation named:=ArithmeticDevelopedCertifiedShift.witnessed.
Definition both Q K Y N E D p n k arg U F L z c:=
 And(sweep Q N E p n U F L(pair z c))(ep Q K Y E D p n k arg U F L(pair z c)).
Lemma no_sweep G Q N E p n U F L z c (h:derives G(Not(shape true z))):derives G(sweep Q N E p n U F L(pair z c)).
Proof.
 apply ArithmeticDevelopedSweepPriceQuery.introduce;intros J f y b A B ca i cb j a t more eq0 _ literal _ _ _.
 pose proof(more _ h)as neg;unfold Not in neg;cbn[rename_formula]in neg;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in neg.
 apply false_elim;eapply imp_elim;[exact neg|exact(ArithmeticFusedOccurrenceCopyHead.shape_at J true(rn f z)a t(transitivity _ _ _ _ eq0 literal))].
Qed.
Lemma absent G Q K Y N E D p n k arg U F L z c (h:derives G(Not(shape true z))):derives G(both Q K Y N E D p n k arg U F L z c).
Proof.
 apply and_intro;[exact(no_sweep _ _ _ _ _ _ _ _ _ _ _ h)|].
 apply ArithmeticDevelopedEndpointPriceQuery.introduce;intros J f cb raw script V more _ _;rewrite ArithmeticCallSyntax.pair_rename.
 apply no_sweep;pose proof(more _ h)as neg;unfold Not in neg;cbn[rename_formula]in neg;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in neg;exact neg.
Qed.
Theorem at_signed G X Z K Y N E D p n k arg fn x W o U cutoff grid (v:nat->term) F L ar al
 (mx:derives G(conditions(obs X)))(raw:derives G(model(grid 3)(grid 2)(Succ(grid 3))))(marks:derives G(ArithmeticStampCopyProgram.model(grid 5)(grid 2)(Succ(grid 3))(grid 4)))
 (callee:derives G(signed X Z n D(lam(v 7)(v 11))U(stamp beta v)))(caller:derives G(src X N E fn x W o))(outer:derives G(named cutoff U(pi(o 0)(o 1))))
 (actual:derives G(pass grid beta v))(guard:derives G(keep p n ar al(v 8)(v 10)))
 (right:derives G(both(obs X)K Y N E D p n k arg(o 0)ar al(v 8)(v 10))):
 derives G(Or(shape true(v 11))(both(obs X)K Y N E D p n k arg W F L(v 12)(v 13))).
Proof.
 eapply or_elim;[apply(classical G(shape true(v 12)))| |apply or_right,absent,here].
 match goal with |-derives (?H::?C) _=>pose(J:=H::C);pose(is_lam:=here C H)end.
 pose(mv:=and_right _ _ _ (and_right _ _ _ actual)).
 pose(choice:=ArithmeticFusedOccurrenceCopyChoice.both_shapes J true(box grid)Zero(v 8)(v 10)(v 11)(v 17)(v 12)(v 13)
  (under _ _ _ (and_intro _ _ _ raw marks))(under _ _ _ (and_intro _ _ _ (and_right _ _ _ mv)(and_left _ _ _ mv)))is_lam).
 eapply or_elim;[exact choice|apply or_left,here|apply or_right].
 match goal with |-derives (?H::?C) _=>pose(I:=H::C);pose(data:=here C H);pose(up:=fun A (h:derives G A)=>under C H _ (under _ _ _ h))end.
 pose(ch:=and_left _ _ _ data);pose(ids:=and_right _ _ _ (and_right _ _ _ data)).
 pose(same:=ArithmeticDevelopedSelectedCallerIdentity.at_caller I X Z n D(v 7)(v 11)U(stamp beta v)N E fn x W o cutoff(box grid)(up _ mx)(up _ raw)(up _ callee)ch(up _ caller)(up _ outer)).
 apply and_intro;[eapply ArithmeticDevelopedSelectedQueryReturn.on_sweep|eapply ArithmeticDevelopedSelectedQueryReturn.on_endpoint];
 first[exact same|exact(and_left _ _ _ ids)|exact(and_right _ _ _ ids)|exact(up _ guard)|exact(up _ (and_left _ _ _ right))|exact(up _ (and_right _ _ _ right))].
Qed.
Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Theorem cases G X Z P w Q U D V C0 oh th a0 a1 depth uf p q n fn x W o left lmark arg0 rmark f0 fl ar al
 (v:nat->term) K Y k arg F L E
 (addr:=fun idx=>nth idx[Succ n;E;a0;a1;depth;uf]Zero)(grid:=ArithmeticLiftedPassStorage.fields p)
 (auth:derives G(grant X Z P w Q U D V C0 oh th))(law:derives G(ArithmeticDevelopedDeclarationPolicy.law X w V))(level:derives G(Eq n(w 3)))
 (caller:derives G(src X(Succ n)E fn x W o))
 (lhs:derives G(reg X Z P w addr fn(o 10)left lmark(pi(o 0)(o 1))(o 9)(o 11)))
 (rhs:derives G(reg X Z P w addr x(o 12)arg0 rmark(o 0)(o 3)(o 13)))
 (fs:bd G p depth left lmark)(ft:bd G p n f0 fl)(fp:derives G(path p(key depth left lmark)(key n f0 fl)))
 (rs:bd G p depth arg0 rmark)(rt:bd G p n ar al)(rp:derives G(path p(key depth arg0 rmark)(key n ar al)))
 (leaf:derives G(Not(shape false fn)))(app:derives G(shape false x))
 (store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (actual:derives G(pass grid beta v))(edge:derives G(ArithmeticLiftedPassConstructors.seen grid n f0 fl(lam(v 7)(v 11))(stamp beta v)))
 (recursive:derives G(both(obs X)K Y(Succ n)E D p n k arg(o 0)ar al(v 8)(v 10))):
 derives G(Or(And(shape true(v 11))(prod W))(both(obs X)K Y(Succ n)E D p n k arg W F L(v 12)(v 13))).
Proof.
 pose(tables:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store))).
 pose(known:=ArithmeticDevelopedRegisteredLeafCallee.at_sweep G X Z P w Q U D V C0 oh th addr p n fn x W o left lmark f0 fl grid(lam(v 7)(v 11))(stamp beta v)(v 7)(v 11)
  auth level caller lhs fs ft fp leaf tables edge(eq_reflexivity _ _)).
 pose(shift:=ArithmeticDevelopedSelectedCallerIdentity.registered_shift G X Z P w Q U D V C0 oh th addr p n fn x W o left lmark f0 fl grid(lam(v 7)(v 11))(stamp beta v)(v 7)(v 11)
  auth law level caller lhs fs ft fp leaf tables edge(eq_reflexivity _ _)).
 pose(no:=ArithmeticDevelopedNestedArgumentPrice.at_registered G X Z P w Q U D V C0 oh th addr p n x(o 0)(o 12)arg0 rmark(o 3)(o 13)ar al auth level rhs rs rt rp app).
 pose(guard:=ArithmeticFusedOccurrenceCopySweepRows.skip G p n ar al(v 8)(v 10)no).
 pose(alts:=at_signed G X Z K Y(Succ n)E D p n k arg fn x W o V(w 4)grid v F L ar al ltac:(field auth)
  (ArithmeticDevelopedRegisteredBeta.raw_table G p q store frame)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ store)))
  known caller shift actual guard recursive).
 eapply or_elim;[exact alts| |apply or_right,here].
 apply or_left,and_intro;[apply here|].
 exact(ArithmeticDevelopedRetainedCallerProduct.at_caller _ X Z n D(v 7)(v 11)V(stamp beta v)(w 4)(Succ n)E fn x W o
  ltac:(apply under;field auth)(under _ _ _ known)(here _ _)(under _ _ _ caller)(under _ _ _ shift)).
Qed.
Theorem at_children G X Z P w Q U D V C0 oh th a0 a1 depth uf p q n fn x W o left lmark arg0 rmark f0 fl ar al
 (v:nat->term) K Y k arg F L E
 (addr:=fun idx=>nth idx[Succ n;E;a0;a1;depth;uf]Zero)(grid:=ArithmeticLiftedPassStorage.fields p)
 (auth:derives G(grant X Z P w Q U D V C0 oh th))(law:derives G(ArithmeticDevelopedDeclarationPolicy.law X w V))(level:derives G(Eq n(w 3)))
 (caller:derives G(src X(Succ n)E fn x W o))
 (lhs:derives G(reg X Z P w addr fn(o 10)left lmark(pi(o 0)(o 1))(o 9)(o 11)))
 (rhs:derives G(reg X Z P w addr x(o 12)arg0 rmark(o 0)(o 3)(o 13)))
 (fs:bd G p depth left lmark)(ft:bd G p n f0 fl)(fp:derives G(path p(key depth left lmark)(key n f0 fl)))
 (rs:bd G p depth arg0 rmark)(rt:bd G p n ar al)(rp:derives G(path p(key depth arg0 rmark)(key n ar al)))
 (leaf:derives G(Not(shape false fn)))(app:derives G(shape false x))
 (store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (actual:derives G(pass grid beta v))(edge:derives G(ArithmeticLiftedPassConstructors.seen grid n f0 fl(lam(v 7)(v 11))(stamp beta v)))
 (recursive:derives G(both(obs X)K Y(Succ n)E D p n k arg(o 0)ar al(v 8)(v 10))):
 derives G(Or(shape true(v 11))(both(obs X)K Y(Succ n)E D p n k arg W F L(v 12)(v 13))).
Proof.
 eapply or_elim;[exact(cases G X Z P w Q U D V C0 oh th a0 a1 depth uf p q n fn x W o left lmark arg0 rmark f0 fl ar al v K Y k arg F L E
 auth law level caller lhs rhs fs ft fp rs rt rp leaf app store frame actual edge recursive)|apply or_left;eapply and_left;apply here|apply or_right,here].
Qed.

Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation clock:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Theorem at_source G X Z P w Q U D V C0 oh th a0 a1 depth uf p q n fn x W o left lmark arg0 rmark f0 fl ar al
 (v:nat->term) K Y k arg F L E
 (addr:=fun idx=>nth idx[Succ n;E;a0;a1;depth;uf]Zero)(grid:=ArithmeticLiftedPassStorage.fields p)
 (auth:derives G(grant X Z P w Q U D V C0 oh th))(law:derives G(ArithmeticDevelopedDeclarationPolicy.law X w V))(level:derives G(Eq n(w 3)))
 (caller:derives G(src X(Succ n)E fn x W o))
 (lhs:derives G(reg X Z P w addr fn(o 10)left lmark(pi(o 0)(o 1))(o 9)(o 11)))
 (rhs:derives G(reg X Z P w addr x(o 12)arg0 rmark(o 0)(o 3)(o 13)))
 (fs:bd G p depth left lmark)(ft:bd G p n f0 fl)(fp:derives G(path p(key depth left lmark)(key n f0 fl)))
 (rs:bd G p depth arg0 rmark)(rt:bd G p n ar al)(rp:derives G(path p(key depth arg0 rmark)(key n ar al)))
 (leaf:derives G(Not(shape false fn)))(app:derives G(shape false x))
 (store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (actual:derives G(pass grid beta v))(edge:derives G(ArithmeticLiftedPassConstructors.seen grid n f0 fl(lam(v 7)(v 11))(stamp beta v)))
 (recursive:derives G(both(obs X)K Y(Succ n)E D p n k arg(o 0)ar al(v 8)(v 10)))
 (F0:ArithmeticTypingOffsetParameters.parameters) T0 R0 budget u r
 (res:sup G(obs X)K(dst F0 T0 R0)F0 T0 R0 budget u r)(paid:derives G(clock(obs X)K(dst F0 T0 R0)F0 u r(ord(obs X))))
 (place:derives G(scene(obs X)F0 u r n k E D arg))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (retained:derives G(Imp(shape true(v 11))(sweep(obs X)(Succ n)E p n W F L(pair(v 12)(v 13))))):
 derives G(both(obs X)K Y(Succ n)E D p n k arg W F L(v 12)(v 13)).
Proof.
 eapply or_elim;[exact(cases G X Z P w Q U D V C0 oh th a0 a1 depth uf p q n fn x W o left lmark arg0 rmark f0 fl ar al v K Y k arg F L E
 auth law level caller lhs rhs fs ft fp rs rt rp leaf app store frame actual edge recursive)| |apply here].
 match goal with |- derives (?S0::?C) _=>pose(J:=S0::C);pose(h:=here C S0);pose(up:=fun A (a:derives G A)=>under C S0 _ a)end.
 pose(query:=imp_elim _ _ _ (up _ retained)(and_left _ _ _ h)).
 apply and_intro;[exact query|].
 eapply(ArithmeticDevelopedProductEndpointQuery.from_source J X K F0 T0 R0 budget u r n k E D arg W Y p F L(v 12)(v 13)(binary TApp fn x)).
 - destruct res;constructor;apply under;assumption.
 - exact(up _ paid).
 - exact(up _ place).
 - apply under;field(and_left _ _ _ caller).
 - exact(and_right _ _ _ h).
 - exact(up _ my).
 - exact query.
Qed.
End ArithmeticDevelopedSelectedBetaQueries.
Print Assumptions ArithmeticDevelopedSelectedBetaQueries.at_children.
Print Assumptions ArithmeticDevelopedSelectedBetaQueries.at_source.
