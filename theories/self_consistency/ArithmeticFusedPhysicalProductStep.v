(** Advance both dependent product components at consecutive digits of
    the actual operand history. The preceding classifier is the only
    supplied read. All returned raw and read records use the original M. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticFusedMovingProductHead ArithmeticFusedMovingProductRead ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticFusedPaidReadReturn ArithmeticFusedPhysicalDigitScope ArithmeticFusedPaidCopyBounds ArithmeticFusedMarkedOperandHistory
 ArithmeticNormalHistoryRows ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticParallelPassObservation ArithmeticWorkerBodyParallelProgram
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticProjectedRawInput
 ArithmeticScopePolynomialRecovery ArithmeticFusedZeroBinderPrice ArithmeticTypedSourcePackets ArithmeticBinaryConstructors ArithmeticFusedPathDeclarationSquarePrice.
Module ArithmeticFusedPhysicalProductStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation act:=ArithmeticParallelPassObservation.actual. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation dig:=ArithmeticBoundedDigits.digitF. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation room:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation pi:=(binary TPi). Local Abbreviation raw M a B t:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[Zero;a;B;t]).
Local Abbreviation site:=ArithmeticFusedSymbolicResidualProduct.exposed. Local Abbreviation paired:=ArithmeticFusedMovingProductHead.paired.
Local Opaque iterate.
Local Ltac fee m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Lemma adjacent G q n x last len word i y z (p:derives G(pos q n x last len word(Succ i)y))(after:derives G(dig word(Succ(q 0))i z)):
 derives G(act q n y z).
Proof.
 pose(hist:=and_left _ _ _ p). pose(named:=and_right _ _ _ p).
 pose(row:=ArithmeticNormalHistoryRows.use_rows G(q 0)(q 5)n word len i(ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ hist)(and_left _ _ _ named)).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact row];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticParallelPassObservation.actual_rename.
 match goal with |-derives (?A::?C) _=>pose(f:=fun a=>2+a);pose(J:=A::C);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(q 0) A);pose(hit:=here C A)end.
 pose proof(m _ (and_right _ _ _ named))as dy;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in dy.
 pose proof(m _ after)as dz;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in dz.
 pose(ey:=ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ (and_left _ _ _ hit)dy).
 pose(ez:=ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ hit))dz).
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ hit))];eqs.
Qed.

Lemma raw_scope G M v n y B old (mm:derives G(conditions M))(fund:derives G(room v M))
 (sy:sc G n y)(sb:sc G(Succ n)B)(nn:derives G(Le n(iterate 1752 v)))(oo:derives G(Le old(iterate 1752 v)))(value:derives G(raw M y B old)):sc G n old.
Proof.
 exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|].
 eapply(ArithmeticFusedSymbolicClassifierAdvance.scope_of G(syntax_bound M)(syntax_table M)n B y old _ (original_model _ _ mm)value sy sb).
 intros J f m [W [R [mr sr]]];rewrite fact_rename.
 pose(w:=iterate 1752(rn f v)). pose(M1:=rename_parameters f M).
 eapply(ArithmeticScopePolynomialRecovery.from_fields J W R(syntax_bound M1)(syntax_table M1)w(rn f n)(rn f old));[exact mr|
 exact(original_model _ _ ltac:(lift m mm conditions_rename))| |exact sr|fee m nn|fee m oo].
 pose proof(m _ fund)as funds;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in funds.
 pose(F:=ArithmeticFusedPhysicalDigitScope.fee).
 eapply transitive;[apply(ArithmeticFusedZeroBinderPrice.one F _ ArithmeticFusedPhysicalDigitScope.fee_sub eq_refl);apply reflexive|].
 unfold w;rewrite <-iterate_add;eapply transitive;[eapply(height_monotone _ 3413);apply PeanoNat.Nat.leb_le;vm_compute;reflexivity|exact(and_left _ _ _ funds)].
Qed.

Definition proceed G M v n B z old a b d X:=forall J f fresh k (e:site J(rn f n)(rn f old)fresh(rn f a)(rn f b)(rn f d)),
 mv G J f->derives J(Le fresh(iterate 805(rn f v)))->derives J(Le k(rn f d))->
 derives J(raw(rename_parameters f M)(rn f z)(rn f B)fresh)->derives J(read(rename_parameters f M)(rn f n)fresh k(pi(rn f a)(rn f b)))->
 derives J(paired(rename_parameters f M)(rename_parameters f M)J(rn f n)(rn f old)fresh(rn f a)(rn f b)(rn f d)k e)->derives J(rename_formula f X).
Theorem at_digits G M q v n x last len word i y z B old a b d X
 (mm:derives G(conditions M))(fund:derives G(room v M))(fq:derives G(fr q))(sx:sc G n x)(sb:sc G(Succ n)B)
 (nn:derives G(Le n(iterate 652 v)))(bb:derives G(Le B(iterate 652 v)))(cap:derives G(Le(q 0)(iterate 650 v)))
 (dd:derives G(Le d(iterate 1752 v)))(out:derives G(Le(pi a b)(iterate 1752 v)))
 (prev:derives G(pos q n x last len word(Succ i)y))(here0:derives G(pos q n x last len word i z))
 (value:derives G(raw M y B old))(rd:derives G(read M n old d(pi a b)))(go:proceed G M v n B z old a b d X):derives G X.
Proof.
 pose(bound:=fun j t (at0:derives G(pos q n x last len word j t))=>and_right _ _ _ (ArithmeticFusedPaidCopyBounds.position _ _ _ _ _ _ _ _ _ _ cap at0)).
 pose(scope:=fun j t(at0:derives G(pos q n x last len word j t))=>ArithmeticFusedPhysicalDigitScope.at_price _ _ _ _ _ _ _ _ _ _ _ mm fq sx at0 nn(bound j t at0)(and_left _ _ _ fund)).
 pose(sy:=scope _ _ prev). pose(sz:=scope _ _ here0). pose(base:=iterate 652 v).
 assert(fit:derives G(Le(iterate 153 base)(syntax_bound M)))by(unfold base;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);lia|exact(and_left _ _ _ fund)]).
 pose(mr:=original_model _ _ mm). pose(cost:=ArithmeticFusedPaidReadReturn.raw_at G(syntax_bound M)(syntax_table M)M base n y B old mr mm sy sb nn(bound _ _ prev)bb fit value).
 pose(pay:=height_monotone 805 1752 ltac:(lia)G v).
 assert(oo:derives G(Le old(iterate 1752 v)))by(eapply transitive;[exact(and_left _ _ _ cost)|unfold base;rewrite <-iterate_add;exact pay]).
 pose(nw:=transitive _ _ _ _ nn(height_monotone 652 1752 ltac:(lia)G v)).
 pose(so0:=raw_scope G M v n y B old mm fund sy sb nw oo value).
 pose(edge:=adjacent _ _ _ _ _ _ _ _ _ _ prev(and_right _ _ _ (and_right _ _ _ here0))).
 eapply(ArithmeticFusedSymbolicClassifierAdvance.at_pass G q(syntax_bound M)(syntax_table M)n B y z old X fq mr edge value sb sy sz so0).
 intros J f fresh m ad. pose(M1:=rename_parameters f M). pose(v1:=rn f v). pose(small:=iterate 652 v1).
 pose(mm1:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose proof(m _ fit)as fit1;cbn[rename_formula]in fit1;unfold base in fit1;rewrite !iterate_rename in fit1.
 pose(new0:=ArithmeticFusedPaidReadReturn.raw_at J _ _ M1 small(rn f n)(rn f z)(rn f B)fresh
   (ArithmeticFusedSymbolicClassifierAdvance.original _ _ _ _ _ _ ad)mm1(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sz)
   (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)ltac:(fee m nn)ltac:(fee m (bound i z here0))ltac:(fee m bb)fit1
   (ArithmeticFusedSymbolicClassifierAdvance.value _ _ _ _ _ _ ad)).
 pose proof(and_left _ _ _ new0)as cheap;unfold small in cheap;rewrite <-iterate_add in cheap.
 pose proof(m _ rd)as first;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in first.
 pose proof(m _ fund)as funds;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in funds.
 assert(room1:derives J(Le(iterate 164(iterate 1752 v1))(iterate 3413 v1)))by(rewrite <-iterate_add;apply height_monotone;lia).
 pose proof(m _ out)as eo;cbn[rename_formula]in eo;rewrite ArithmeticBinaryConstructors.binary_rename,iterate_rename in eo.
 eapply(ArithmeticFusedMovingProductRead.from_one J M1(iterate 1752 v1)(rn f n)(rn f B)(rn f z)(rn f old)fresh(rn f d)(rn f a)(rn f b)_ mm1 first ad
   ltac:(fee m nw)(transitive _ _ _ _ cheap(height_monotone 805 1752 ltac:(lia)J v1))ltac:(fee m dd)eo
   (transitive _ _ _ _ room1(and_left _ _ _ funds))(transitive _ _ _ _ room1(and_right _ _ _ funds))).
 intros K g k e more le next both;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun j=>g(f j)). pose(move:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof(more _ cheap)as sz1;cbn[rename_formula]in sz1;unfold v1 in sz1;rewrite iterate_rename,rename_term_comp in sz1.
 pose proof(more _ (and_right _ _ _ new0))as raw1;rewrite fact_rename in raw1;cbn[map]in raw1;rewrite !rename_term_comp in raw1.
 change(derives K(raw(rename_parameters g M1)(rn fg z)(rn fg B)(rn g fresh)))in raw1.
 unfold M1 in raw1;rewrite ArithmeticCapturedBetaEndpoint.model_comp in raw1.
 unfold M1 in both,next;rewrite ArithmeticCapturedBetaEndpoint.model_comp in both,next.
 rewrite !rename_term_comp in le;repeat rewrite rename_term_comp in next. generalize dependent e;rewrite !rename_term_comp;intros e both.
 exact(go K fg(rn g fresh)k e move sz1 le raw1 next both).
Qed.
End ArithmeticFusedPhysicalProductStep.
Print Assumptions ArithmeticFusedPhysicalProductStep.at_digits.
