(** Recover the two typed components when the physical operand still reduces.
    The physical checker reads its actual classifier. Typing and normality
    come from the independently checked lower row at the operand's endpoint. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram ArithmeticTypedSourcePackets
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypedSourceProductTyping ArithmeticBetaProductTyping
 ArithmeticFusedCompactVariableOrigin ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticCapturedBinderRead ArithmeticFusedHigherCalleeHistory ArithmeticFusedHigherCalleeRead
 ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicClassifierAdvance ArithmeticSubstitutionCrossModel ArithmeticDevelopedReadbackAgreement
 ArithmeticGuardedHeadStorePath ArithmeticHeadPathProgram ArithmeticNormalizedFacts ArithmeticClauseFormula ArithmeticFusedFixedStandardRead ArithmeticDevelopedPhysicalOperandTransport ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticTermTowerBounds
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSweptClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation obs:=ArithmeticFusedHigherCalleeHistory.observed_components.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed. Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation src M op xs:=(fact(syntax_table M)(Succ(syntax_bound M))op xs).
Local Ltac same:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

Local Abbreviation models:=ArithmeticTypedSourceTransfer.models. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Lemma together G P Q Z(mp:derives G(models P))(mq:derives G(conditions Q))
 (go:forall J f K,mv G J f->derives J(conditions K)->derives J(inc(rename_parameters f P)K)->derives J(inc(rename_parameters f Q)K)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(B:=ArithmeticFusedZeroSelection.sum[syntax_bound P;normal_bound P;syntax_bound Q;normal_bound Q]).
 eapply(ArithmeticSourceModelWitnesses.with_model G B Z);intros J f R N T A m _ _ _ _ cfg.
 pose(K:=ArithmeticTypedModelSyntax.instance(rn f B)R N T A).
 assert(includes:forall U,derives G(models U)->derives G(Le(syntax_bound U)B)->derives G(Le(normal_bound U)B)->derives J(inc(rename_parameters f U)K)).
 { intros U bank s n;apply and_intro;[lift m bank ArithmeticTypedSourceTransfer.models_rename|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ cfg)|apply and_intro]].
   - eapply transitive;[exact(m _ s)|apply ArithmeticTypedModelSyntax.syntax_cover].
   - eapply transitive;[exact(m _ n)|apply ArithmeticTypedModelSyntax.normal_cover]. }
 eapply(go J f K m cfg);apply includes;first[exact mp|exact(ArithmeticTypedSourceTransfer.joint _ _ mq)|unfold B;ArithmeticFusedZeroSelection.pick].
Qed.
Lemma form G P Q n D T cb j L H da db a b Z (mp:derives G(models P))(mq:derives G(conditions Q))
 (type0:derives G(typed P n D T(srt cb)))(value:derives G(src P Natural[cb;j]))(shape:derives G(Eq T(pi a b)))
 (left:derives G(read Q n L da a))(right:derives G(read Q(Succ n)H db b))
 (go:forall J f Y c i d k,mv G J f->derives J(conditions Y)->derives J(obs Y(rn f n)(rn f D)(rn f j)(rn f L)(rn f H)(rn f a)(rn f b)(rn f da)(rn f db)c i d k)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(together G P Q Z mp mq);intros J f Y more my ip iq.
 pose proof(more _ type0)as data;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename in data.
 pose proof(more _ shape)as eqp;cbn[rename_formula]in eqp;rewrite ArithmeticBinaryConstructors.binary_rename in eqp.
 assert(formed:derives J(ty Y(rn f n)(rn f D)(pi(rn f a)(rn f b))(srt(rn f cb)))).
 { eapply ArithmeticFactTransport.transport;[|exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ _ _ ip(and_left _ _ _ data))];same. }
 assert(normal:derives J(nf Y(rn f n)(pi(rn f a)(rn f b)))).
 { eapply ArithmeticFactTransport.transport;[|exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ ip(and_right _ _ _ data))];same. }
 pose(numeric:=ArithmeticTypedSourceTransfer.numeric _ _ _ Natural [rn f cb;rn f j] ip ltac:(lift more value fact_rename)).
 pose(l:=ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ iq ltac:(lift more left ArithmeticTypedSourcePackets.read_rename)).
 pose(r:=ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ iq ltac:(lift more right ArithmeticTypedSourcePackets.read_rename)).
 eapply(ArithmeticBetaProductTyping.at_sort J Y(rn f n)(rn f D)(rn f a)(rn f b)(srt(rn f cb))(rn f cb)(rn f j)(rename_formula f Z)my normal formed(eq_reflexivity _ _)numeric).
 intros K g c i d k ext parts;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(go K _ (rename_parameters g Y)c i d k(join _ _ _ _ _ more ext)ltac:(lift ext my conditions_rename)).
 unfold obs;apply and_intro;[|apply and_intro].
 - clearbody l;change (derives J(read Y(rn f n)(rn f L)(rn f da)(rn f a))) in l.
   pose proof(ext _ l)as s;rewrite ArithmeticTypedSourcePackets.read_rename,!rename_term_comp in s;exact s.
 - clearbody r;change (derives J(read Y(Succ(rn f n))(rn f H)(rn f db)(rn f b))) in r.
   pose proof(ext _ r)as s;rewrite ArithmeticTypedSourcePackets.read_rename in s;cbn[rename_term]in s;repeat rewrite rename_term_comp in s;exact s.
 - repeat rewrite rename_term_comp in parts;exact parts.
Qed.

Definition classified G (s:nat->term) count L H script Z:=forall J f Y k da db a b ca i cb j,mv G J f->derives J(conditions Y)->
 derives J(Le(Add(rn f count)k)(rn f script))->derives J(Eq k(ArithmeticCapturedBinderRead.script false da db))->derives J(Eq(rn f(s 6))(pi a b))->
 derives J(obs Y(rn f(s 0))(rn f(s 1))(rn f(s 10))(rn f L)(rn f H)a b da db ca i cb j)->derives J(rename_formula f Z).
Lemma at_path G P Q s t x h y e W R N T A S new count left0 right0 script Z
 (mp:derives G(models P))(mq:derives G(conditions Q))(endpoint:derives G(row P s t x h y e))
 (mr:derives G(model W R(Succ W)))(normal:derives G(ArithmeticNormalizedFacts.model N R(Succ W)T(Succ N)))
 (heads:derives G(ArithmeticHeadPathProgram.model A T(Succ N)S))(path:derives G(ArithmeticHeadPathProgram.fact A S(s 0)new count(pi left0 right0)))
 (rd:derives G(read Q(s 0)new script(s 6)))(go:classified G s count left0 right0 script Z):derives G Z.
Proof.
 pose(target:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ endpoint))))).
 assert(num:derives G(src P Natural[s 9;s 10]))by(eapply and_left;do 7 eapply and_right;exact endpoint).
 eapply(ArithmeticFusedHigherCalleeRead.components G Q W R N T A S(s 0)new count left0 right0 script(s 6)Z mq mr normal heads path rd).
 intros J f Y k da db a b more my _ fee split0 shape left right.
 pose proof(more _ target)as typed0;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename in typed0.
 eapply(form J(rename_parameters f P)Y(rn f(s 0))(rn f(s 1))(rn f(s 6))(rn f(s 9))(rn f(s 10))_ _ da db a b(rename_formula f Z)
 ltac:(lift more mp ArithmeticTypedSourceTransfer.models_rename)my typed0 ltac:(lift more num fact_rename)shape left right).
 intros K g Y1 ca i cb j ext mw parts;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(ext _ fee)as pay;cbn[rename_formula rename_term]in pay;rewrite !rename_term_comp in pay.
 pose proof(ext _ split0)as scr;cbn[rename_formula]in scr;unfold ArithmeticCapturedBinderRead.script,ArithmeticCapturedBinderRead.inner in scr;
 rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in scr.
 pose proof(ext _ shape)as sh;cbn[rename_formula]in sh;rewrite rename_term_comp,ArithmeticBinaryConstructors.binary_rename in sh.
 repeat rewrite rename_term_comp in parts.
 exact(go K _ Y1(rn g k)(rn g da)(rn g db)(rn g a)(rn g b)ca i cb j(join _ _ _ _ _ more ext)mw pay scr sh parts).
Qed.

Theorem at_read_models G P Q s t x h y e narg raw script total new L H price Z
 (mp:derives G(models P))(mq:derives G(conditions Q))(endpoint:derives G(row P s t x h y e))
 (actual:derives G(src Q Substitute[Zero;narg;s 4;raw]))(read0:derives G(read Q(s 0)raw script(s 6)))
 (advance:adv G(s 0)(s 4)narg total new)(site:exposed G(s 0)total new L H price)
 (go:forall J f Y k da db a b ca i cb j,mv G J f->derives J(conditions Y)->
 derives J(Le(Add(rn f(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ site))k)(rn f script))->
 derives J(Eq k(ArithmeticCapturedBinderRead.script false da db))->derives J(Eq(rn f(s 6))(pi a b))->
 derives J(obs Y(rn f(s 0))(rn f(s 1))(rn f(s 10))
 (rn f(ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ site))(rn f(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ site))
 a b da db ca i cb j)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(eq0:=ArithmeticSubstitutionCrossModel.unique G(syntax_bound Q)(syntax_table Q)_ _ Zero narg(s 4)raw new(original_model _ _ mq)
 (ArithmeticFusedSymbolicClassifierAdvance.original _ _ _ _ _ _ advance)actual(ArithmeticFusedSymbolicClassifierAdvance.value _ _ _ _ _ _ advance)).
 assert(rd:derives G(read Q(s 0)new script(s 6)))by(eapply ArithmeticFactTransport.transport;[|exact read0];same).
 destruct site as [W N C A R T S Std ch first second c0 c1 c2 paid head0 dpath bpath left0 right0 count next tally ed eb].
 destruct next as [W1 R1 V S1 N1 T1 A1 H1 mr mdev normal heads price0 pass path].
 exact(at_path G P Q s t x h y e W1 R1 N1 T1 A1 H1 new count left0 right0 script Z mp mq endpoint mr normal heads path rd go).
Qed.
Theorem at_read G P Q s t x h y e narg raw script total new L H price Z
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(endpoint:derives G(row P s t x h y e))
 (actual:derives G(src Q Substitute[Zero;narg;s 4;raw]))(read0:derives G(read Q(s 0)raw script(s 6)))
 (advance:adv G(s 0)(s 4)narg total new)(site:exposed G(s 0)total new L H price)
 (go:forall J f Y k da db a b ca i cb j,mv G J f->derives J(conditions Y)->
 derives J(Le(Add(rn f(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ site))k)(rn f script))->
 derives J(Eq k(ArithmeticCapturedBinderRead.script false da db))->derives J(Eq(rn f(s 6))(pi a b))->
 derives J(obs Y(rn f(s 0))(rn f(s 1))(rn f(s 10))
 (rn f(ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ site))(rn f(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ site))
 a b da db ca i cb j)->derives J(rename_formula f Z)):derives G Z.
Proof. exact(at_read_models G P Q s t x h y e narg raw script total new L H price Z (ArithmeticTypedSourceTransfer.joint _ _ mp) mq endpoint actual read0 advance site go). Qed.
Definition booked G (s:nat->term) count L H bound Z:=forall J f d,mv G J f->derives J(Le d(rn f bound))->
 classified J(rr f s)(rn f count)(rn f L)(rn f H)d(rename_formula f Z).
Lemma at_booked_path G P Q s t x h y e W1 R1 N1 T1 A1 H1 raw new count l b budget Z
 (mp:derives G(models P))(mq:derives G(conditions Q))(endpoint:derives G(row P s t x h y e))
 (mr:derives G(model W1 R1(Succ W1)))(normal:derives G(ArithmeticNormalizedFacts.model N1 R1(Succ W1)T1(Succ N1)))
 (heads:derives G(ArithmeticHeadPathProgram.model A1 T1(Succ N1)H1))(path:derives G(ArithmeticHeadPathProgram.fact A1 H1(s 0)new count(pi l b)))
 (funded:derives G(ArithmeticFusedFixedStandardRead.receipt Q budget(s 0)raw(s 6)))(eq0:derives G(Eq raw new))
 (go:booked G s count l b budget Z):derives G Z.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 1 budget);[|exact funded].
 unfold ArithmeticQuantifierBlocks.raise;pose(f:=fun i:nat=>1+i).
 match goal with |-derives (?F::?J) _=>pose(K:=F::J);pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G budget F);
 pose proof(here J F)as book end.
 assert(rd:derives K(read(rename_parameters f Q)(rn f(s 0))(rn f new)(Var 0)(rn f(s 6)))).
 { change (derives K(read(rename_parameters f Q)(rn f(s 0))(rn f raw)(Var 0)(rn f(s 6)))) in book.
   eapply ArithmeticFactTransport.transport;[|exact book];repeat first[split|apply eq_reflexivity|exact(m _ eq0)|exact tt]. }
 pose proof(m _ path)as route;rewrite ArithmeticHeadPathProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in route.
 eapply(at_path K(rename_parameters f P)(rename_parameters f Q)(rr f s)(rn f t)(rn f x)(rn f h)(rn f y)(rn f e)
 (rn f W1)(rn f R1)(rn f N1)(rn f T1)(rn f A1)(rn f H1)(rn f new)(rn f count)(rn f l)(rn f b)(Var 0)(rename_formula f Z)).
 - lift m mp ArithmeticTypedSourceTransfer.models_rename.
 - lift m mq conditions_rename.
 - lift m endpoint ArithmeticCapturedLowerEntry.row_ren.
 - lift m mr model_rename.
 - lift m normal ArithmeticNormalizedFacts.model_rename.
 - lift m heads ArithmeticHeadPathProgram.model_rename.
 - exact route.
 - exact rd.
 - apply(go K f(Var 0)m);apply under,here.
Qed.
Theorem at_paid_models G P Q s t x h y e narg raw v total new L H price Z
 (mp:derives G(models P))(mq:derives G(conditions Q))(endpoint:derives G(row P s t x h y e))
 (spent:derives G(ArithmeticDevelopedPhysicalOperandTransport.receipt Q v(s 0)narg(s 4)raw(s 6)))
 (advance:adv G(s 0)(s 4)narg total new)(site:exposed G(s 0)total new L H price)
 (go:booked G s(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ site)
 (ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ site)(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ site)(ArithmeticTermTowerBounds.iterate 2202 v)Z):derives G Z.
Proof.
 pose(eq0:=ArithmeticSubstitutionCrossModel.unique G(syntax_bound Q)(syntax_table Q)_ _ Zero narg(s 4)raw new(original_model _ _ mq)
 (ArithmeticFusedSymbolicClassifierAdvance.original _ _ _ _ _ _ advance)(and_left _ _ _ spent)(ArithmeticFusedSymbolicClassifierAdvance.value _ _ _ _ _ _ advance)).
 destruct site as [W N C A R T S Std ch first second c0 c1 c2 price0 head0 dpath bpath l b count next tally ed eb].
 destruct next as [W1 R1 V S1 N1 T1 A1 H1 mr mdev normal heads cost pass path].
 exact(at_booked_path G P Q s t x h y e W1 R1 N1 T1 A1 H1 raw new count l b(ArithmeticTermTowerBounds.iterate 2202 v)Z
 mp mq endpoint mr normal heads path(and_right _ _ _ spent)eq0 go).
Qed.
Theorem at_paid G P Q s t x h y e narg raw v total new L H price Z
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(endpoint:derives G(row P s t x h y e))
 (spent:derives G(ArithmeticDevelopedPhysicalOperandTransport.receipt Q v(s 0)narg(s 4)raw(s 6)))
 (advance:adv G(s 0)(s 4)narg total new)(site:exposed G(s 0)total new L H price)
 (go:booked G s(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ site)
 (ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ site)(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ site)(ArithmeticTermTowerBounds.iterate 2202 v)Z):derives G Z.
Proof. exact(at_paid_models G P Q s t x h y e narg raw v total new L H price Z (ArithmeticTypedSourceTransfer.joint _ _ mp) mq endpoint spent advance site go). Qed.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Theorem at_endpoint_models G n total new L H price(site:exposed G n total new L H price)
 J f P Q D z ann B y V ca i cb j t x h u e a v Z (m:mv G J f)
 (ss:=slots(rn f n)D z ann B y V ca i cb j)
 (mp:derives J(models P))(mq:derives J(conditions Q))(endpoint:derives J(row P ss t x h u e))
 (spent:derives J(ArithmeticDevelopedPhysicalOperandTransport.receipt Q v(rn f n)a B(rn f new)V))
 (go:booked J ss(rn f(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ site))
 (rn f(ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ site))(rn f(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ site))
 (ArithmeticTermTowerBounds.iterate 2202 v)Z):derives J Z.
Proof.
 destruct site as [W N C A R T S Std ch first second c0 c1 c2 price0 head0 dpath bpath l b count next tally ed eb].
 destruct next as [W1 R1 V1 S1 N1 T1 A1 H1 mr mdev normal heads cost pass path].
 pose proof(m _ path)as route;rewrite ArithmeticHeadPathProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in route.
 eapply(at_booked_path J P Q ss t x h u e(rn f W1)(rn f R1)(rn f N1)(rn f T1)(rn f A1)(rn f H1)(rn f new)(rn f new)
 (rn f count)(rn f l)(rn f b)(ArithmeticTermTowerBounds.iterate 2202 v)Z mp mq endpoint).
 - lift m mr model_rename.
 - lift m normal ArithmeticNormalizedFacts.model_rename.
 - lift m heads ArithmeticHeadPathProgram.model_rename.
 - exact route.
 - exact(and_right _ _ _ spent).
 - apply eq_reflexivity.
 - exact go.
Qed.
Theorem at_endpoint G n total new L H price(site:exposed G n total new L H price)
 J f P Q D z ann B y V ca i cb j t x h u e a v Z (m:mv G J f)
 (ss:=slots(rn f n)D z ann B y V ca i cb j)
 (mp:derives J(conditions P))(mq:derives J(conditions Q))(endpoint:derives J(row P ss t x h u e))
 (spent:derives J(ArithmeticDevelopedPhysicalOperandTransport.receipt Q v(rn f n)a B(rn f new)V))
 (go:booked J ss(rn f(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ site))
 (rn f(ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ site))(rn f(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ site))
 (ArithmeticTermTowerBounds.iterate 2202 v)Z):derives J Z.
Proof. exact(at_endpoint_models G n total new L H price site J f P Q D z ann B y V ca i cb j t x h u e a v Z m (ArithmeticTypedSourceTransfer.joint _ _ mp) mq endpoint spent go). Qed.
End ArithmeticDevelopedSweptClassifier.
Print Assumptions ArithmeticDevelopedSweptClassifier.at_read.
Print Assumptions ArithmeticDevelopedSweptClassifier.at_paid.
Print Assumptions ArithmeticDevelopedSweptClassifier.at_endpoint.
