(** Read a substituted classifier at any physical codomain digit, with
    its operand fixed. The same bounded checker is used at every digit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticTypedSourcePackets ArithmeticProjectedRawInput ArithmeticModelCarrier
 ArithmeticFusedPathDeclarationSquare ArithmeticFusedCopiedClassifierSquare ArithmeticFusedCopiedClassifierRead ArithmeticFusedCopiedClassifierDigit ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedCodomainPass ArithmeticDevelopedReadbackSupply ArithmeticFusedPaidReadReturn ArithmeticFusedCalleeReceipt
 ArithmeticParallelPassObservation ArithmeticFusedMarkedOperandHistory ArithmeticFusedPaidCopyBounds ArithmeticFusedPhysicalDigitScope ArithmeticGuardedSubstitutionSweep
 ArithmeticNeutralClassifierReadback ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticRankedHistoryAtDigit ArithmeticRankedHistoryDescent ArithmeticRankedOccurrenceInduction ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticClauseFormula ArithmeticNormalHistorySyntax ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedCodomainHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation upsc:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation raw M:=(ArithmeticGuardedSubstitutionSweep.raw(syntax_bound M)(syntax_table M)). Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation act:=ArithmeticParallelPassObservation.actual. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation priced:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation pair:=ArithmeticNeutralClassifierReadback.pair. Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation all:=ArithmeticBoundedQuantifierBlocks.exists_block.
Local Ltac fee m h:=let t:=fresh in pose proof(m _ h)as t;cbn[rename_formula]in t;rewrite iterate_rename in t;exact t.
Local Opaque iterate.

Lemma forwarded G M p w n x B C a h z b (mm:derives G(conditions M))(fp:derives G(fr p))(sx:sc G n x)(sb:sc G(Succ n)B)
 (edge:derives G(act p(Succ n)B C))(r0:derives G(raw M B x a))(r1:derives G(raw M C x b))(old:derives G(read M n a h z))
 (nn:derives G(Le n w))(bb:derives G(Le b w))(zz:derives G(Le z w))(hh:derives G(Le h w))
 (bs:derives G(Le(iterate 164 w)(syntax_bound M)))(bn:derives G(Le(iterate 164 w)(normal_bound M))):derives G(priced M w n x C z).
Proof.
 pose(mr:=original_model _ _ mm).
 eapply(ArithmeticFusedCodomainPass.fixed_argument G p(syntax_bound M)(syntax_table M)(syntax_bound M)(syntax_table M)n B C x a b _ fp mr mr sb sx edge r0 r1).
 intros J f W R H m raw0 pass e.
 eapply(ArithmeticDevelopedReadbackSupply.forward J(rename_parameters f M)true(rn f n)(rn f a)(rn f h)(rn f z)(rn f b)W W R H _
 ltac:(lift m mm conditions_rename)ltac:(lift m old ArithmeticTypedSourcePackets.read_rename)raw0 pass(or_right _ _ _ e)).
 intros K g P c later mp _ price rd;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticFusedCalleeReceipt.priced_ren.
 pose(both:=join _ _ _ _ _ m later). pose(fg:=fun t=>g(f t)).
 change(derives K(read P(rn g(rn f n))(rn g(rn f b))c(rn g(rn f z))))in rd;repeat rewrite rename_term_comp in rd.
 rewrite rename_term_comp in price;pose(cc:=transitive _ _ _ _ price(both _ hh)).
 eapply(ArithmeticFusedCalleeReceipt.pack K(rename_parameters fg M)(rn fg w)(rn fg n)(rn fg x)(rn fg C)(rn fg z)(rn fg b)c(both _ bb)cc).
 apply and_intro;[lift both r1 ArithmeticGuardedSubstitutionSweep.raw_ren|].
 exact(ArithmeticFusedPaidReadReturn.recover K P(rename_parameters fg M)(rn fg w)(rn fg n)(rn fg b)c(rn fg z)mp ltac:(lift both mm conditions_rename)
 ltac:(fee both bs)ltac:(fee both bn)(both _ nn)(both _ bb)cc(both _ zz)rd).
Qed.

Lemma step G M p E w n x B C z (mm:derives G(conditions M))(fp:derives G(fr p))(sx:sc G n x)(sb:sc G(Succ n)B)(sc1:sc G(Succ n)C)
 (edge:derives G(act p(Succ n)B C))(start:derives G(priced M w n x B z))(nn:derives G(Le n E))(xx:derives G(Le x E))(cc:derives G(Le C E))
 (grow:derives G(Le(iterate 153 E)w))(zz:derives G(Le z w))(bs:derives G(Le(iterate 164 w)(syntax_bound M)))
 (bn:derives G(Le(iterate 164 w)(normal_bound M))):derives G(priced M w n x C z).
Proof.
 eapply(ArithmeticProjectedRawInput.observe G E n Zero x C _ sx sc1(zero _ _)nn xx cc);intros J f b m result.
 destruct result as [R mr new _ bound]. pose(Q:=rename_parameters f M).
 pose(mq:=ltac:(lift m mm conditions_rename):derives J(conditions Q)).
 assert(limit:derives G(Le(iterate 153 E)(syntax_bound M)))by(eapply transitive;[exact grow|eapply transitive;[apply increasing|exact bs]]).
 pose(nw:=transitive _ _ _ _ nn(transitive _ _ _ _ (increasing 153 G E)grow)).
 pose(r1:=ArithmeticModelCarrier.original_fact J _ _ _ _ _ _ ltac:(fee m limit) mr(original_model _ _ mq)new).
 assert(bw:derives J(Le b(rn f w)))by(eapply transitive;[exact bound|fee m grow]).
 eapply(ArithmeticFusedCalleeReceipt.open_pair J Q(rn f w)(rn f n)(rn f x)(rn f B)(rn f z)_ ltac:(lift m start ArithmeticFusedCalleeReceipt.priced_ren)).
 intros K g a h next _ hh got;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticFusedCalleeReceipt.priced_ren.
 pose(both:=join _ _ _ _ _ m next). pose(fg:=fun j=>g(f j)).
 clearbody r1;change(derives J(raw Q(rn f C)(rn f x)b))in r1.
 unfold Q in got;repeat rewrite rename_term_comp in got;rewrite ArithmeticCapturedBetaEndpoint.model_comp in got.
 rewrite rename_term_comp in hh. pose proof(next _ r1)as raw1;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in raw1;repeat rewrite rename_term_comp in raw1.
 change(derives K(raw(rename_parameters g Q)(rn fg C)(rn fg x)(rn g b)))in raw1;unfold Q in raw1;rewrite ArithmeticCapturedBetaEndpoint.model_comp in raw1.
 pose proof(next _ bw)as bbound;cbn[rename_formula]in bbound;rewrite rename_term_comp in bbound.
 eapply(forwarded K(rename_parameters fg M)(ren fg p)(rn fg w)(rn fg n)(rn fg x)(rn fg B)(rn fg C)a h(rn fg z)(rn g b));
 [lift both mm conditions_rename|lift both fp ArithmeticParallelPassObservation.frame_rename|exact(upsc _ _ _ _ _ both sx)|exact(upsc _ _ _ _ _ both sb)|
 lift both edge ArithmeticParallelPassObservation.actual_rename|exact(and_left _ _ _ got)|exact raw1|exact(and_right _ _ _ got)|exact(both _ nw)|exact bbound|exact(both _ zz)|exact hh|fee both bs|fee both bn].
Qed.

Definition entry (p:nat->term) B:=all 2(p 10)(pair(up 2(p 6))(up 2(p 7))(up 2(p 8))(up 2(p 9))
 (up 2(p 11))(up 2(p 12))(up 2 B)(up 2(p 13))(Var 1)(Var 0)).
Definition motive:ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive (fun p _ _ B _ _ _=>entry p B) _ _ _ _).
 - intros;apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and;apply fact_bounded.
 - intros;unfold entry;rewrite (H 6),(H 7),(H 8),(H 9),(H 10),(H 11),(H 12),(H 13);reflexivity.
 - intros;unfold entry;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticNeutralClassifierReadback.pair_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity.
 - intros;unfold entry;rewrite ArithmeticGroundHornSyntax.block_subst,ArithmeticNeutralClassifierReadback.pair_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity.
Defined.
Definition slots p n x z B len L M w i:=nth i[p 0;p 5;Succ n;L;len;B;syntax_bound M;syntax_table M;normal_bound M;normal_table M;w;n;x;z]Zero.

Theorem at_bound height (raw_room:805 <= height)(read_room:height+164 <= 3413) G M p v n x B last len L i C z
 (mm:derives G(conditions M))(rs:derives G(fund v M))(fp:derives G(fr p))(sx:sc G n x)(sb:sc G(Succ n)B)
 (nn:derives G(Le(Succ n)(iterate 652 v)))(xx:derives G(Le x(iterate 652 v)))(zz:derives G(Le z(iterate height v)))
 (cap:derives G(Le(p 0)(iterate 650 v)))(loc:derives G(pos p(Succ n)B last len L i C))(start:derives G(priced M(iterate height v)n x B z)):
 derives G(priced M(iterate height v)n x C z).
Proof.
 pose(s:=slots p n x z last len L M(iterate height v)).
 eapply(ArithmeticRankedHistoryAtDigit.at_digit G motive s B i C);[|exact(and_left _ _ _ loc)|exact start|exact(and_left _ _ _ (and_right _ _ _ loc))|exact(and_right _ _ _ (and_right _ _ _ loc))].
 intros J f m j a b hi da db edge earlier. pose(Q:=rename_parameters f M). pose(q:=ren f p). pose(v1:=rn f v).
 pose(mq:=ltac:(lift m mm conditions_rename):derives J(conditions Q)). pose(fq:=ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename):derives J(fr q)).
 pose proof(m _ rs)as paid;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in paid.
 pose proof(m _ loc)as pos0;rewrite ArithmeticFusedMarkedOperandHistory.position_ren in pos0.
 pose(tour:=and_left _ _ _ pos0).
 assert(pa:derives J(pos q(Succ(rn f n))(rn f B)(rn f last)(rn f len)(rn f L)(Succ j)a))by(apply and_intro;[exact tour|apply and_intro;assumption]).
 assert(pb:derives J(pos q(Succ(rn f n))(rn f B)(rn f last)(rn f len)(rn f L)j b)).
 {apply and_intro;[exact tour|apply and_intro;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (successor_right _ _ _ hi))|exact db]]. }
 pose(limit:=ltac:(fee m cap):derives J(Le(q 0)(iterate 650 v1))).
 pose(bound:=fun j t (h:derives J(pos q(Succ(rn f n))(rn f B)(rn f last)(rn f len)(rn f L)j t))=>and_right _ _ _ (ArithmeticFusedPaidCopyBounds.position _ _ _ _ _ _ _ _ _ _ limit h)).
 pose(scoped:=fun j t (h:derives J(pos q(Succ(rn f n))(rn f B)(rn f last)(rn f len)(rn f L)j t))=>ArithmeticFusedPhysicalDigitScope.at_price _ _ _ _ _ _ _ _ _ _ _ mq fq(upsc _ _ _ _ _ m sb)h ltac:(fee m nn)(bound j t h)(and_left _ _ _ paid)).
 change(derives J(priced Q(rn f(iterate height v))(rn f n)(rn f x)a(rn f z)))in earlier;rewrite iterate_rename in earlier.
 change(derives J(priced Q(rn f(iterate height v))(rn f n)(rn f x)b(rn f z)));rewrite iterate_rename.
 pose(E:=iterate 652 v1). pose(w:=iterate height v1).
 assert(rawfit:derives J(Le(iterate 153 E)w))by(unfold E,w;rewrite <-iterate_add;apply height_monotone;lia).
 assert(readfit:derives J(Le(iterate 164 w)(iterate 3413 v1)))by(unfold w;rewrite <-iterate_add;apply height_monotone;lia).
 exact(step J Q q E w(rn f n)(rn f x)a b(rn f z)mq fq(upsc _ _ _ _ _ m sx)(scoped _ _ pa)(scoped _ _ pb)edge earlier
 (transitive _ _ _ _ (successor_right J (rn f n) _ (reflexive _ _))ltac:(fee m nn))(ltac:(fee m xx))(bound _ _ pb)rawfit ltac:(fee m zz)
 (transitive _ _ _ _ readfit(and_left _ _ _ paid))(transitive _ _ _ _ readfit(and_right _ _ _ paid))).
Qed.
Theorem at_digit G M p v n x B last len L i C z
 (mm:derives G(conditions M))(rs:derives G(fund v M))(fp:derives G(fr p))(sx:sc G n x)(sb:sc G(Succ n)B)
 (nn:derives G(Le(Succ n)(iterate 652 v)))(xx:derives G(Le x(iterate 652 v)))(zz:derives G(Le z(iterate 2202 v)))
 (cap:derives G(Le(p 0)(iterate 650 v)))(loc:derives G(pos p(Succ n)B last len L i C))(start:derives G(priced M(iterate 2202 v)n x B z)):
 derives G(priced M(iterate 2202 v)n x C z).
Proof. exact(at_bound 2202 ltac:(lia) ltac:(lia) G M p v n x B last len L i C z mm rs fp sx sb nn xx zz cap loc start). Qed.
Theorem two_digits G Q P M W R n k u a B s ar br ur total h T rawT d z v p last len L i y q end0 steps H j C
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(mm:derives G(conditions M))(paid:derives G(fund v M))
 (data:derives G(ArithmeticFusedPathDeclarationSquare.diagram W R n k u a B s ar br ur total))(source:derives G(read Q(Succ n)s h T))
 (copy:derives G(fact(syntax_table P)(Succ(syntax_bound P))Substitute[k;u;T;rawT]))(target:derives G(read P n rawT d z))
 (room:derives G(ArithmeticFusedCopiedClassifierRead.bounds v n rawT d z h))
 (fp:derives G(fr p))(fq:derives G(fr q))(cap:derives G(Le(p 0)(iterate 650 v)))(cap1:derives G(Le(q 0)(iterate 650 v)))
 (arg:derives G(pos p n ar last len L i y))(cod:derives G(pos q(Succ n)br end0 steps H j C))(nn:derives G(Le(Succ n)(iterate 652 v))):
 derives G(priced M(iterate 2202 v)n y C z).
Proof.
 pose(small:=transitive _ _ _ _ (successor_right G n _ (reflexive _ _))nn).
 pose(bb:=and_left _ _ _ (ArithmeticFusedPaidCopyBounds.position _ _ _ _ _ _ _ _ _ _ cap1 cod)).
 pose(yy:=and_right _ _ _ (ArithmeticFusedPaidCopyBounds.position _ _ _ _ _ _ _ _ _ _ cap arg)).
 pose(initial:=ArithmeticFusedCopiedClassifierDigit.at_source G Q P M W R n k u a B s ar br ur total h T rawT d z v p last len L i y mq mp mm paid data source copy target room fp cap arg small bb).
 eapply(ArithmeticFusedCopiedClassifierSquare.scopes _ _ _ _ _ _ _ _ _ _ _ _ _ _ data);intros J f m sa sb.
 pose(Q1:=rename_parameters f M). pose(mq1:=ltac:(lift m mm conditions_rename):derives J(conditions Q1)).
 pose proof(m _ paid)as rs;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in rs.
 pose proof(m _ arg)as at0;rewrite ArithmeticFusedMarkedOperandHistory.position_ren in at0.
 pose(sy:=ArithmeticFusedPhysicalDigitScope.at_price _ _ _ _ _ _ _ _ _ _ _ mq1 ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename)sa at0 ltac:(fee m small)ltac:(fee m yy)(and_left _ _ _ rs)).
 assert(bz:derives G(Le z(iterate 1451 v)))by(exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ room))))).
 pose(zz:=transitive _ _ _ _ bz(height_monotone 1451 2202 ltac:(lia)G v)).
 pose proof(m _ initial)as start;rewrite ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename in start.
 rewrite ArithmeticFusedCalleeReceipt.priced_ren,iterate_rename.
 exact(at_digit J Q1(ren f q)(rn f v)(rn f n)(rn f y)(rn f br)(rn f end0)(rn f steps)(rn f H)(rn f j)(rn f C)(rn f z)
 mq1 rs ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename)sy sb ltac:(fee m nn)ltac:(fee m yy)ltac:(fee m zz)ltac:(fee m cap1)
 ltac:(lift m cod ArithmeticFusedMarkedOperandHistory.position_ren)start).
Qed.
End ArithmeticFusedCodomainHistory.
Print Assumptions ArithmeticFusedCodomainHistory.at_digit.
Print Assumptions ArithmeticFusedCodomainHistory.two_digits.
Print Assumptions ArithmeticFusedCodomainHistory.at_bound.
