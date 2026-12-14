(** Construct the shared insertion checker from the actual syntax and
    reduction tables. Its output supplies the same kinds of evidence as
    its input, at the new depth and with the same standard count. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticDomainSyntax
 ArithmeticBinaryConstructors ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticStandardOffsetSetup ArithmeticStandardOffsetCarrier ArithmeticStandardOffsetSyntax
 ArithmeticStandardBounds ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticCountedModelCarrier ArithmeticHeadPathProgram ArithmeticOffsetReadbackInput
 ArithmeticOffsetShiftProgram ArithmeticWeakOffsetSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOperations ArithmeticTypingOffsetOrigin ArithmeticOffsetNormalBridge
 ArithmeticProjectedRawInput ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedZeroSelection ArithmeticSelectedStampPrefixSupply
 ArithmeticDevelopedCallerInsertion ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticDevelopedInsertionModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation std:=ArithmeticStandardProgram.fact. Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain.
Local Abbreviation Q:=ArithmeticTypingOffsetParameters.parameters. Local Abbreviation sp:=ArithmeticTypingOffsetParameters.standards.
Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation subst0:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation amt:=ArithmeticTypingOffsetParameters.amount. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation cost:=ArithmeticStandardOffsetSetup.src_bound. Local Abbreviation obs:=ArithmeticOffsetShiftProgram.model.
Local Abbreviation edge:=ArithmeticOffsetShiftProgram.fact.

Record packet G n arg cod s l b j:=Packet {
 arg_scope:sc G n arg; body_scope:sc G(Succ n)cod; total_scope:sc G n s; product_scope:sc G n(pi l b);
 substitution:wit G Substitute[Zero;arg;cod;s];
 syntax_width:term;normal_width:term;head_width:term;standard_width:term;
 syntax_table:term;normal_table:term;head_table:term;standard_table:term;
 models:derives G(chain syntax_width normal_width head_width standard_width syntax_table normal_table head_table standard_table);
 walk:derives G(std standard_width standard_table n s j(pi l b)) }.

Definition include_path G q A B C D R N H T n s j V
 (m:derives G(cfg q))(h:derives G(chain A B C D R N H T))
 (a:derives G(Le A(low q)))(b:derives G(Le B(low q)))(c:derives G(Le C(low q)))(d:derives G(Le D(low q)))
 (row:derives G(std D T n s j V)):derives G(ArithmeticStandardOffsetSyntax.source(sp q)n s j V).
Proof.
 pose(p:=sp q);pose(M:=ArithmeticTypingOffsetSetup.standard_conditions G q m).
 pose(lo:=ArithmeticOffsetReadbackInput.source_capacity G(low q)(cost p)(ArithmeticTypingOffsetSetup.readback_input_capacity G q m)).
 pose(r:=ArithmeticModelCarrier.original_included G _ _ _ _ (transitive _ _ _ _ a lo)
 (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ h)(ArithmeticStandardOffsetCarrier.source_model _ _ M)).
 pose(v:=ArithmeticRelativeModelCarrier.included_models G _ _ _ _ _ _ _ _ _ (transitive _ _ _ _ b lo)
 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (transitive _ _ _ _ a lo))r
 (ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ h)(ArithmeticStandardOffsetCarrier.source_auxiliary _ _ M)).
 pose(pre:=and_right _ _ _ (ArithmeticTypingOffsetSetup.readback_preconditions _ _ m)).
 pose(hc:=ArithmeticStandardBounds.source_cover _ _ _ (and_left _ _ _ pre));pose(tc:=ArithmeticStandardBounds.source_cover _ _ _ (and_right _ _ _ pre)).
 pose(ch:=transitive _ _ _ _ (transitive _ _ _ _ c lo)hc).
 pose(y:=ArithmeticRelativeModelCarrier.included_models G _ _ _ _ _ _ _ _ _ ch
 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (transitive _ _ _ _ b lo))v
 (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ h)(ArithmeticStandardOffsetSetup.source_path _ _ M)).
 exact(ArithmeticCountedModelCarrier.standard _ _ _ _ _ _ _ _ _ _ _ _ _ (transitive _ _ _ _ (transitive _ _ _ _ d lo)tc)ch y
 (ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ h)(ArithmeticStandardOffsetSetup.source_standard _ _ M)row).
Qed.

Definition after G q n k arg cod s l b j arg' h x y z
 (data:derives G(ArithmeticDevelopedCallerInsertion.inputs q n k arg cod s l b j arg'))
 (new:derives G(ArithmeticDevelopedCallerInsertion.carried q n arg' h x y z j))
 (ch:derives G(off q(Succ k)(amt q)cod h))(cx:derives G(off q k(amt q)s x))
 (cy:derives G(off q k(amt q)(pi l b)(pi y z))):packet G(Add n(amt q))arg' h x y z j.
Proof.
 pose(m:=and_left _ _ _ data);pose(hk:=and_left _ _ _ (and_right _ _ _ data));pose(p:=subst0 q).
 pose(mp:=ArithmeticTypingOffsetModels.substitution_conditions _ _ m);pose(d:=ArithmeticTypingOffsetModels.amount_input_bound _ _ m).
 pose(raw:=ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ mp);pose(sf:=ArithmeticTypingOffsetModels.scope_input_fact G q Scope).
 pose(M:=ArithmeticTypingOffsetSetup.standard_conditions G q m);pose(weak:=ArithmeticStandardOffsetCarrier.weak_conditions _ _ M).
 refine(Packet _ _ _ _ _ _ _ _ _ _ _ _ _
 (ArithmeticOffsetNormalBridge.original_bound(sp q))(ArithmeticStandardOffsetSetup.out_aux_bound(sp q))
 (ArithmeticStandardOffsetSetup.new_path_bound(sp q))(ArithmeticStandardOffsetSetup.new_standard_bound(sp q))
 (ArithmeticOffsetNormalBridge.original_table(sp q))(ArithmeticStandardOffsetSetup.out_aux(sp q))
 (ArithmeticStandardOffsetSetup.new_path_table(sp q))(ArithmeticStandardOffsetSetup.new_standard_table(sp q)) _ (and_right _ _ _ new)).
 - eexists;eexists;split;[exact raw|eapply(ArithmeticOffsetSubstitutionCarrier.offset_scope G p n k(amt q)arg arg' mp d hk (sf [n;arg] m ltac:(field data)));field data].
 - eexists;eexists;split;[exact raw|exact(ArithmeticOffsetSubstitutionCarrier.body_scope G p n k(amt q)cod h mp d hk (sf [Succ n;cod] m ltac:(field data))ch)].
 - eexists;eexists;split;[exact raw|exact(ArithmeticOffsetSubstitutionCarrier.offset_scope G p n k(amt q)s x mp d hk (sf [n;s] m ltac:(field data))cx)].
 - eexists;eexists;split;[exact raw|exact(ArithmeticOffsetSubstitutionCarrier.offset_scope G p n k(amt q)(pi l b)(pi y z) mp d hk (sf [n;pi l b] m ltac:(field data))cy)].
 - eexists;eexists;split;[exact(ArithmeticTypingOffsetModels.target_original G q m)|exact(and_left _ _ _ new)].
 - apply and_intro;[exact(ArithmeticWeakOffsetSetup.target_original _ _ weak)|apply and_intro;[exact(ArithmeticWeakOffsetSetup.target_auxiliary _ _ weak)|apply and_intro;[exact(ArithmeticStandardOffsetSetup.target_path _ _ M)|exact(ArithmeticStandardOffsetSetup.target_standard _ _ M)]]].
Defined.

Theorem at_named G W R T n k d arg cod s l b j arg' target
 (mr:derives G(model W R(Succ W)))(mt:derives G(obs W R(Succ W)T(Succ W)))
 (cut:derives G(Le k n))(actual:derives G(edge T(Succ W)k d arg arg'))(old:packet G n arg cod s l b j)
 (go:forall J f q h x y z,ext G J f->derives J(cfg q)->amt q=rn f d->
 packet J(Add(rn f n)(rn f d))(rn f arg')h x y z(rn f j)->
 derives J(off q(Succ(rn f k))(rn f d)(rn f cod)h)->derives J(off q(rn f k)(rn f d)(rn f l)y)->
 derives J(off q(Succ(rn f k))(rn f d)(rn f b)z)->derives J(rename_formula f target)):derives G target.
Proof.
 destruct old as [[U [UR [um us]]] [V [VR [vm vs]]] [Y [YR [ym ys]]] [Z [ZR [zm zs]]] [F [FR [fm fs]]] A B C D X N H S0 chain0 run].
 pose(w:=ArithmeticFusedZeroSelection.sum[U;V;Y;Z;F;A;B;C;D;W]).
 eapply(ArithmeticSelectedStampPrefixSupply.offset G w d target);intros J f q move width amount m.
 assert(bounds:forall t,ArithmeticFusedZeroSelection.position t [U;V;Y;Z;F;A;B;C;D;W]->derives J(Le(rn f t)(low q))).
 { intros t at0;rewrite width;exact(move _ (ArithmeticFusedZeroSelection.component G _ _ at0)). }
 assert(data:derives J(ArithmeticDevelopedCallerInsertion.inputs q(rn f n)(rn f k)(rn f arg)(rn f cod)(rn f s)(rn f l)(rn f b)(rn f j)(rn f arg'))).
 { apply and_intro;[exact m|apply and_intro;[exact(move _ cut)|]].
   let inscope w0 r0 model0 row0:=eapply(ArithmeticTypingOffsetModels.old_scope_fact J q Scope _ m);
     eapply(ArithmeticModelCarrier.original_fact J(rn f w0)_(rn f r0)_ Scope);
     [apply(bounds w0);repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|
     lift move model0 model_rename|exact(ArithmeticTypingOffsetSetup.source_original _ _ m)|
     let t:=fresh in pose proof(move _ row0)as t;rewrite fact_rename in t;cbn[map]in t;try rewrite ArithmeticBinaryConstructors.binary_rename in t;exact t] in
   apply and_intro;[inscope U UR um us|apply and_intro;[inscope V VR vm vs|apply and_intro;[inscope Y YR ym ys|apply and_intro;[inscope Z ZR zm zs|]]]].
   apply and_intro.
   - eapply ArithmeticModelCarrier.original_fact;[apply(bounds F);repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|lift move fm model_rename|exact(ArithmeticTypingOffsetSetup.source_original _ _ m)|lift move fs fact_rename].
   - apply and_intro.
     + eapply(include_path J q(rn f A)(rn f B)(rn f C)(rn f D)(rn f X)(rn f N)(rn f H)(rn f S0));[exact m|lift move chain0 ArithmeticStandardChainSyntax.chain_rename|
       apply bounds;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|
       apply bounds;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|
       apply bounds;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|
       apply bounds;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|
       pose proof(move _ run)as a;rewrite ArithmeticStandardProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in a;exact a].
     + rewrite amount;eapply(ArithmeticCountedModelCarrier.offset J(rn f W)(rn f R)(rn f T)).
       * eapply transitive;[apply(bounds W);repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|].
         eapply transitive;[exact(ArithmeticTypingOffsetModels.source_input_bound _ _ m)|exact(ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m))].
       * lift move mr model_rename.
       * exact(ArithmeticTypingOffsetOperations.offset_original _ _ m).
       * lift move mt ArithmeticOffsetShiftProgram.model_rename.
       * exact(ArithmeticTypingOffsetOperations.offset_model _ _ m).
       * lift move actual ArithmeticOffsetShiftProgram.fact_rename. }
 eapply(ArithmeticDevelopedCallerInsertion.at_offset J q _ _ _ _ _ _ _ _ _ _ data);intros K g h x y z more out ch cx cy dl db.
 pose proof(more _ data)as D0;rewrite ArithmeticDevelopedCallerInsertion.inputs_ren in D0.
 pose(a:=after K(qr g q) _ _ _ _ _ _ _ _ _ h x y z D0 out ch cx cy).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in a.
 assert(e:amt(qr g q)=rn(fun i=>g(f i))d)by(change(rn g(amt q)=rn(fun i=>g(f i))d);rewrite amount,rename_term_comp;reflexivity).
 rewrite e in a. eapply(go K _ (qr g q) h x y z(ArithmeticSourceStageSelection.compose _ _ _ _ _ move more));[exact(and_left _ _ _ D0)|exact e|exact a| | |].
 all:change(rn g(amt q))with(amt(qr g q))in ch,dl,db;rewrite e in ch,dl,db;repeat rewrite rename_term_comp in ch,dl,db;assumption.
Qed.
End ArithmeticDevelopedInsertionModels.
Print Assumptions ArithmeticDevelopedInsertionModels.at_named.
