(** At each digit of a reducing operand, carry the classifier read in the
    same checker. The script never exceeds the original literal certificate.
    The raw substitution is recovered from the actual scoped digit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticNeutralClassifierReadback
 ArithmeticFusedCalleeReceipt ArithmeticFusedMarkedOperandHistory ArithmeticFusedPhysicalDigitScope ArithmeticFusedPaidCopyBounds ArithmeticFusedPaidReadReturn
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticTypedSourcePackets
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax
 ArithmeticClauseAssignments ArithmeticFusedReturnedProductHead ArithmeticBinaryConstructors ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticNormalHistorySyntax.
Module ArithmeticFusedPhysicalClassifierHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pair M:=(ArithmeticNeutralClassifierReadback.pair(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation price:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation room:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Opaque iterate.
Local Ltac fee m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Definition sample M w n y B u d:=exists_block 2 w (And(Le(Var 0)(up 2 d))
 (ArithmeticNeutralClassifierReadback.pair(up 2(syntax_bound M))(up 2(syntax_table M))(up 2(normal_bound M))(up 2(normal_table M))(up 2 n)(up 2 y)(up 2 B)(up 2 u)(Var 1)(Var 0))).
Lemma sample_ren M w n y B u d f:rename_formula f(sample M w n y B u d)=
 sample(rename_parameters f M)(rn f w)(rn f n)(rn f y)(rn f B)(rn f u)(rn f d).
Proof. unfold sample;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn[rename_formula];rewrite ArithmeticNeutralClassifierReadback.pair_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G M w n y B u d z k(bz:derives G(Le z w))(bk:derives G(Le k w))(paid:derives G(Le k d))(p:derives G(pair M n y B u z k)):
 derives G(sample M w n y B u d).
Proof.
 eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>k|_=>z end)).
 - intros [|[|i]] lim;first[exact bk|exact bz|lia].
 - cbn[subst_formula];rewrite ArithmeticNeutralClassifierReadback.pair_sub,!ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Qed.
Theorem at_digit G M q v n x B u last len L i y raw d
 (mm:derives G(conditions M))(fund:derives G(room v M))(fq:derives G(frame q))(sx:sc G n x)(sb:sc G(Succ n)B)
 (nn:derives G(Le n(iterate 652 v)))(bb:derives G(Le B(iterate 652 v)))(cap:derives G(Le(q 0)(iterate 650 v)))
 (dd:derives G(Le d(iterate 1752 v)))(uu:derives G(Le u(iterate 1752 v)))
 (before:derives G(pair M n x B u raw d))(digit:derives G(pos q n x last len L i y)):
 derives G(sample M(iterate 1752 v)n y B u d).
Proof.
 pose(bound:=and_right _ _ _ (ArithmeticFusedPaidCopyBounds.position _ _ _ _ _ _ _ _ _ _ cap digit)).
 pose(sy:=ArithmeticFusedPhysicalDigitScope.at_price _ _ _ _ _ _ _ _ _ _ _ mm fq sx digit nn bound(and_left _ _ _ fund)).
 eapply(ArithmeticFusedMarkedOperandHistory.at_digit G M q n B x last len L i y raw d u _ mm fq sx sb before digit).
 intros J f Q z k m mq cheap rd;rewrite sample_ren,iterate_rename.
 pose(v1:=rn f v). pose(small:=iterate 652 v1). pose(w:=iterate 1752 v1).
 pose proof(m _ fund)as funds;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in funds.
 assert(bs:derives J(Le(iterate 164 w)(iterate 3413 v1)))by(unfold w;rewrite <-iterate_add;apply height_monotone;lia).
 assert(low:derives J(Le(iterate 153 small)w))by(unfold small,w;rewrite <-iterate_add;apply height_monotone;lia).
 pose(kk:=transitive _ _ _ _ cheap ltac:(fee m dd)).
 pose(res:=ArithmeticFusedPaidReadReturn.at_script J Q(rename_parameters f M)small w(rn f n)(rn f y)(rn f B)(rn f u)z k mq
 ltac:(lift m mm conditions_rename)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sy)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)
 ltac:(fee m nn)ltac:(fee m bound)ltac:(fee m bb)low ltac:(fee m uu)kk(transitive _ _ _ _ bs(and_left _ _ _ funds))(transitive _ _ _ _ bs(and_right _ _ _ funds))rd).
 eapply(pack _ _ _ _ _ _ _ _ z k);[exact(transitive _ _ _ _ (and_left _ _ _ res)low)|exact kk|exact cheap|exact(and_right _ _ _ res)].
Qed.
Lemma open_sample G M w n y B u d X (entry:derives G(sample M w n y B u d))
 (go:forall J f z k,mv G J f->derives J(Le z(rn f w))->derives J(Le k(rn f d))->derives J(pair(rename_parameters f M)(rn f n)(rn f y)(rn f B)(rn f u)z k)->
 derives J(rename_formula f X)):derives G X.
Proof.
 eapply(eliminate 2);[|exact entry];unfold raise.
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G w A);pose(row:=here C A)end.
 eapply(go _ _ (Var 1)(Var 0)m);[apply under,ArithmeticClauseAssignments.variable_bound;lia|exact(and_left _ _ _ row)|exact(and_right _ _ _ row)].
Qed.
(** One bounded arithmetic statement covers every named digit of the
    history, with the same ceiling and original parent script throughout. *)
Definition tour M w q n B u len word d:=alls 2 (Add len(Exp(Succ(q 0))))
 (Imp(And(Le(Var 1)(up 2 len))(ArithmeticBoundedDigits.digitF(up 2 word)(Succ(up 2(q 0)))(Var 1)(Var 0)))
 (sample(up_parameters 2 M)(up 2 w)(up 2 n)(Var 0)(up 2 B)(up 2 u)(up 2 d))).
Lemma sample_bounded M w n y B u d:bounded(sample M w n y B u d).
Proof. apply exists_bounded,bounded_and;[constructor|apply bounded_and;apply ArithmeticCheckerFacts.fact_bounded]. Qed.
Lemma tour_bounded M w q n B u len word d:bounded(tour M w q n B u len word d).
Proof. apply alls_bounded,bounded_imp;[apply bounded_and;[constructor|apply ArithmeticBoundedDigits.digit_bounded]|apply sample_bounded]. Qed.
Theorem all_digits G M q v n x B u last len L raw d (mm:derives G(conditions M))(fund:derives G(room v M))
 (fq:derives G(frame q))(sx:sc G n x)(sb:sc G(Succ n)B)(nn:derives G(Le n(iterate 652 v)))(bb:derives G(Le B(iterate 652 v)))
 (cap:derives G(Le(q 0)(iterate 650 v)))(dd:derives G(Le d(iterate 1752 v)))(uu:derives G(Le u(iterate 1752 v)))
 (before:derives G(pair M n x B u raw d))(hist:derives G(ArithmeticNormalHistorySyntax.history(q 0)(q 5)n x last len L)):
 derives G(tour M(iterate 1752 v)q n B u len L d).
Proof.
 unfold tour;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?A::?C) _=>pose(f:=fun i=>2+i);pose(J:=A::C);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G (Add len(Exp(Succ(q 0)))) A);pose(named:=here C A)end.
 change (up 2(iterate 1752 v)) with (rn f(iterate 1752 v));rewrite iterate_rename.
 eapply(at_digit J(rename_parameters f M)(ArithmeticParallelPassObservation.ren f q)(rn f v)(rn f n)(rn f x)(rn f B)(rn f u)(rn f last)(rn f len)(rn f L)(Var 1)(Var 0)(rn f raw)(rn f d)).
 - lift m mm conditions_rename.
 - lift m fund ArithmeticFusedPathDeclarationSquarePrice.radius_ren.
 - lift m fq ArithmeticParallelPassObservation.frame_rename.
 - exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx).
 - exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb).
 - fee m nn.
 - fee m bb.
 - fee m cap.
 - fee m dd.
 - fee m uu.
 - lift m before ArithmeticNeutralClassifierReadback.pair_ren.
 - apply and_intro;[lift m hist ArithmeticNormalHistorySyntax.history_rename|exact named].
Qed.
End ArithmeticFusedPhysicalClassifierHistory.
Print Assumptions ArithmeticFusedPhysicalClassifierHistory.at_digit.
Print Assumptions ArithmeticFusedPhysicalClassifierHistory.all_digits.
