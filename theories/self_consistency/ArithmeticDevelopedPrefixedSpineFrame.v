(** Lift the result for the signed operator to its enclosing application,
    using the actual offset prefix and the concrete child sweep. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction
 ArithmeticDevelopedPrefixDemand ArithmeticDevelopedPrefixSweep ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetContractum
 ArithmeticUniformStampObservers ArithmeticDevelopedSpineSweepChildren ArithmeticDevelopedSpineSweepDemand ArithmeticDevelopedSweptSelection ArithmeticDevelopedSelectedSpine
 ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedCopiedSpineGrade
 ArithmeticFusedOccurrenceCopyTree ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPrefixedSpineFrame.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation app:=(binary TApp).
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation demand:=ArithmeticDevelopedPrefixDemand.demand. Local Abbreviation obs:=ArithmeticDevelopedPrefixDemand.observer.
Local Abbreviation route:=ArithmeticDevelopedPrefixDemand.path. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation line:=ArithmeticDevelopedSpineSweepDemand.line. Local Abbreviation edge:=ArithmeticDevelopedSpineSweepDemand.edge.
Local Abbreviation grid:=ArithmeticDevelopedSpineSweepDemand.grid. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation value:=ArithmeticDevelopedSelectedSpine.result. Local Abbreviation carrier:=ArithmeticFusedCopiedSpineGrade.carrier.
Local Abbreviation model:=ArithmeticUniformStampObservers.models.
Definition answer A(small:bounded A):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 pose(R:=ArithmeticDevelopedSweptSelection.answer A small).
 refine(ArithmeticRankedOccurrenceInduction.Motive(fun e d _ _ _ _ _=>value A e d)_ _ _ _).
 - intros e d n t l i j;exact(ArithmeticRankedOccurrenceInduction.test_bounded R e Zero Zero Zero d Zero Zero).
 - intros e v d n t l i j same;apply(ArithmeticRankedOccurrenceInduction.test_ext R _ _ Zero Zero Zero d Zero Zero);assumption.
 - intros e d n t l i j f;apply(ArithmeticRankedOccurrenceInduction.test_rename R _ Zero Zero Zero d Zero Zero).
 - intros e d n t l i j f;apply(ArithmeticRankedOccurrenceInduction.test_subst R _ Zero Zero Zero d Zero Zero).
Defined.
Lemma tag_ren g l b f:rn f(tag g l b)=tag(rn f g)(rn f l)(rn f b).
Proof. unfold tag;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma path_ren e u a F L f:rename_formula f(route e u a F L)=route(ren f e)(rn f u)(rn f a)(rn f F)(rn f L).
Proof. unfold route;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Lemma at_pass G A small e uf ux bl br k F L y b (mp:derives G(model(obs e)))(tab:derives G(tables(grid e)))
 (cover:derives G(Le(app uf ux)(carrier e)))(src:bounds G(obs e)(e 31)(app uf ux)(tag k bl br))(dst:bounds G(obs e)(e 30)F L)
 (pre:derives G(route e(app uf ux)(tag k bl br)F L))(op:derives G(edge e F L y b))(prior:derives G(demand(answer A small)e uf bl)):
 derives G(value A e(app uf ux)).
Proof.
 eapply(ArithmeticDevelopedPrefixSweep.children G(obs e)(grid e)(e 31)uf ux k bl br(e 30)F L(e 30)y b _ mp src dst pre op).
 intros J z s ext start stop left right full;rewrite ArithmeticDevelopedSweptSelection.value_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(ext _ prior)as rec;rewrite ArithmeticDevelopedPrefixDemand.demand_ren in rec.
 pose(child:=ArithmeticDevelopedPrefixDemand.use J(answer A small)(ren z e)(rn z uf)(rn z bl)(s 0)(s 3)rec start stop left).
 pose proof(ext _ tab)as ready;unfold tables in ready;rewrite ArithmeticLiftedPassProgram.model_ren in ready.
 eapply(ArithmeticDevelopedSpineSweepChildren.children J(answer A small)(ren z e)(rn z uf)Zero Zero(s 0)(s 1)(s 3)(s 4)(s 2)(rn z y)(rn z b)_ ready full child).
 intros K h bit v more bd out mark fields left0 right0 got;rewrite ArithmeticDevelopedSweptSelection.value_ren,ArithmeticBinaryConstructors.binary_rename.
 change(derives K(value A(ren h(ren z e))(rn h(rn z uf))))in got.
 pose proof(ext _ cover)as c;cbn[rename_formula]in c;rewrite ArithmeticBinaryConstructors.binary_rename in c.
 pose proof(more _ c)as c1;cbn[rename_formula]in c1;rewrite ArithmeticBinaryConstructors.binary_rename in c1.
 eapply or_elim;[exact got|apply or_left;eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact c1|apply here]|apply or_right,here].
Qed.
Lemma after_prefix G A small e uf ux bl br k F L (mp:derives G(model(obs e)))(tab:derives G(tables(grid e)))
 (cover:derives G(Le(app uf ux)(carrier e)))(src:bounds G(obs e)(e 31)(app uf ux)(tag k bl br))(dst:bounds G(obs e)(e 30)F L)
 (pre:derives G(route e(app uf ux)(tag k bl br)F L))(prior:derives G(demand(answer A small)e uf bl)):
 derives G(line(answer A small)e(app uf ux)Zero Zero F L).
Proof.
 apply ArithmeticDevelopedSpineSweepDemand.introduce;intros K z y b ext op.
 change(derives K(value A(ren z e)(rn z(app uf ux))));rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext src)as sc;rewrite ArithmeticBinaryConstructors.binary_rename,tag_ren in sc.
 pose proof(ext _ pre)as past;rewrite path_ren,ArithmeticBinaryConstructors.binary_rename,tag_ren in past.
 eapply(at_pass K A small(ren z e)(rn z uf)(rn z ux)(rn z bl)(rn z br)(rn z k)(rn z F)(rn z L)y b);[| | |exact sc|exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext dst)|exact past|exact op|].
 - pose proof(ext _ mp)as v;rewrite ArithmeticUniformStampObservers.models_ren in v;exact v.
 - pose proof(ext _ tab)as v;unfold tables in v;rewrite ArithmeticLiftedPassProgram.model_ren in v;exact v.
 - pose proof(ext _ cover)as v;cbn[rename_formula]in v;rewrite ArithmeticBinaryConstructors.binary_rename in v;exact v.
 - pose proof(ext _ prior)as v;rewrite ArithmeticDevelopedPrefixDemand.demand_ren in v;exact v.
Qed.
Theorem extend G A small e uf ux bl br k (mp:derives G(model(obs e)))(tab:derives G(tables(grid e)))
 (cover:derives G(Le(app uf ux)(carrier e)))(prior:derives G(demand(answer A small)e uf bl)):
 derives G(demand(answer A small)e(app uf ux)(tag k bl br)).
Proof.
 apply ArithmeticDevelopedPrefixDemand.introduce;intros J z F L ext src dst pre.
 rewrite ArithmeticBinaryConstructors.binary_rename,tag_ren in src,pre;rewrite ArithmeticBinaryConstructors.binary_rename.
 eapply(after_prefix J A small(ren z e)(rn z uf)(rn z ux)(rn z bl)(rn z br)(rn z k)F L);[| | |exact src|exact dst|exact pre|].
 - pose proof(ext _ mp)as v;rewrite ArithmeticUniformStampObservers.models_ren in v;exact v.
 - pose proof(ext _ tab)as v;unfold tables in v;rewrite ArithmeticLiftedPassProgram.model_ren in v;exact v.
 - pose proof(ext _ cover)as v;cbn[rename_formula]in v;rewrite ArithmeticBinaryConstructors.binary_rename in v;exact v.
 - pose proof(ext _ prior)as v;rewrite ArithmeticDevelopedPrefixDemand.demand_ren in v;exact v.
Qed.
End ArithmeticDevelopedPrefixedSpineFrame.
Print Assumptions ArithmeticDevelopedPrefixedSpineFrame.extend.
