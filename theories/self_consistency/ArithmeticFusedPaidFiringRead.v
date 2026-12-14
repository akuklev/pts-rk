(** Read a physical callee suffix in the designated checker. The argument
    may still reduce. At every named digit, the same physical suffix pays
    for the new ReadN script. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticGuardedArgumentEndpoint ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticProjectedRawInput
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticGuardedSubstitutionSweep ArithmeticLambdaWorkerProfile ArithmeticNeutralTraceReadback
 ArithmeticNeutralSquarePrice ArithmeticConstructedStandardReadbackSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticSingleModelSelection ArithmeticRelativeModelCarrier ArithmeticNormalHistoryNodeSyntax ArithmeticTypedSourcePackets ArithmeticFusedPaidReadReturn ArithmeticFusedMarkedOperandHistory
 ArithmeticNeutralClassifierReadback ArithmeticDomainSyntax ArithmeticClauseFormula.
Module ArithmeticFusedPaidFiringRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation fields:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sc_up:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package. Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound. Local Abbreviation paid:=ArithmeticNeutralSquarePrice.paid.
Local Abbreviation pair P:=(ArithmeticNeutralClassifierReadback.pair(syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Opaque iterate.
Local Ltac size_up m h:=let z:=fresh in pose proof(m _ h)as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z.
Local Ltac grow h:=eapply transitive;[exact h|apply height_monotone;lia].
Lemma fields_ren q d v f:rename_formula f(fields q d v)=fields(ren f q)(rn f d)(rn f v).
Proof. unfold fields;cbn [rename_formula];rewrite iterate_rename;reflexivity. Qed.

Lemma open_paid G M B n t u w Z (mm:derives G(conditions M))(pk:derives G(pkg B n t u))(pay:derives G(paid B w))
 (bs:derives G(Le w(syntax_bound M)))(bn:derives G(Le w(normal_bound M)))
 (use:forall J f d,mv G J f->derives J(Le d(rn f w))->derives J(read(rename_parameters f M)(rn f n)(rn f t)d(rn f u))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 3 _);[|exact pk].
 match goal with |-derives (?A::?C) _=>pose(J:=A::C);pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G (ArithmeticConstructedStandardReadbackSyntax.storage B) A);pose(h:=here C A)end.
 pose(f:=fun i=>3+i). pose(M1:=rename_parameters f M). pose(B1:=rn f B).
 pose proof(m _ mm)as mm1;rewrite conditions_rename in mm1.
 pose proof(m _ pay)as pay1;unfold paid in pay1;cbn [rename_formula] in pay1;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename,ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename in pay1.
 pose(r:=and_right _ _ _ (and_right _ _ _ h)).
 eapply (use J f (Var 0) m).
 - eapply transitive;[eapply ArithmeticDiscreteOrder.reflects;exact(field_bound J (Var 1)(Succ(nx B1))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
     [rn f n;rn f t;Var 0;rn f u] 2 r)|exact(and_right _ _ _ pay1)].
 - eapply ArithmeticRelativeModelCarrier.two_model_fact;
   [eapply transitive;[exact(and_right _ _ _ pay1)|exact(m _ bn)]|eapply transitive;[exact(and_left _ _ _ pay1)|exact(m _ bs)]|
    exact(and_left _ _ _ h)|exact(original_model _ _ mm1)|exact(and_left _ _ _ (and_right _ _ _ h))|exact(normal_model _ _ mm1)|exact r].
Qed.

Definition use_pair G M n a t u w Z:=forall J f z d,mv G J f->derives J(Le d(rn f w))->
 derives J(pair(rename_parameters f M)(rn f n)(rn f a)(rn f t)(rn f u)z d)->derives J(rename_formula f Z).

Lemma from_value G M Q q v n t a u len z Z (mm:derives G(conditions M))(mq:derives G(conditions Q))(fq:derives G(frame q))
 (sa:sc G n a)(st:sc G(Succ n)t)(nn:derives G(Le n v))(aa:derives G(Le a v))(tt0:derives G(Le t v))
 (uu:derives G(Le u(iterate 301 v)))(fee:derives G(fields q len v))(norm:derives G(nf Q n u))
 (bs:derives G(Le(iterate 1100 v)(syntax_bound M)))(bn:derives G(Le(iterate 1100 v)(normal_bound M)))
 (size:derives G(Le z(q 0)))(contract:derives G(raw(q 2)(q 1)t a z))(walk:derives G(pre(q 0)(q 5)n z u len))
 (use:use_pair G M n a t u(iterate 1100 v) Z):derives G Z.
Proof.
 pose(mr:=and_left _ _ _ fq).
 pose(cap:=transitive _ _ _ _ (height_monotone 153 1100 ltac:(lia) G v)bs).
 pose(copied:=ArithmeticFusedPaidReadReturn.raw_at G(q 2)(q 1)M v n a t z mr mm sa st nn aa tt0 cap contract).
 eapply (ArithmeticFusedSymbolicClassifierAdvance.scope_of G(q 2)(q 1)n t a z _ mr contract sa st).
 intros J f m scoped. pose(v1:=rn f v). pose(q1:=ren f q).
 pose proof(m _ copied)as h;cbn [rename_formula] in h;rewrite iterate_rename,fact_rename in h.
 pose(Q1:=rename_parameters f Q). pose(M1:=rename_parameters f M).
 pose(pkg0:=ArithmeticNeutralTraceReadback.read J q1 v1(rn f n)(rn f z)(rn f u)(rn f len)Q1
   ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename) ltac:(lift m mq conditions_rename)
   ltac:(lift m norm ArithmeticHereditaryNormalSyntax.normal_rename)scoped
   ltac:(eapply transitive;[exact(m _ nn)|apply increasing]) ltac:(grow (and_left _ _ _ h))
   (m _ size)ltac:(lift m walk ArithmeticLambdaWorkerProfile.prefix_rename)).
 pose(pr:=ArithmeticNeutralTraceReadback.price J q1(rn f n)(rn f u)(rn f len)v1 ltac:(eapply transitive;[exact(m _ nn)|apply increasing])
    ltac:(size_up m uu)ltac:(lift m fee fields_ren)).
 eapply (open_paid J M1 _ _ _ _ _ _ ltac:(lift m mm conditions_rename)pkg0 pr ltac:(size_up m bs)ltac:(size_up m bn)).
 intros K g d more cost r;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 unfold v1 in cost;rewrite <- (iterate_rename 1100 v f),rename_term_comp in cost.
 apply (use K _ (rn (fun i=>g(f i)) z) d (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)cost).
 apply and_intro.
 - pose proof(more _ (and_right _ _ _ h))as sub;rewrite fact_rename in sub;cbn [map] in sub;rewrite !rename_term_comp in sub;exact sub.
 - unfold M1 in r;rewrite ArithmeticSingleModelSelection.model_comp,!rename_term_comp in r;exact r.
Qed.
Theorem at_firing G M Q q v n t a u L len Z (mm:derives G(conditions M))(mq:derives G(conditions Q))(fq:derives G(frame q))
 (sa:sc G n a)(st:sc G(Succ n)t)(nn:derives G(Le n v))(aa:derives G(Le a v))(tt0:derives G(Le t v))
 (uu:derives G(Le u(iterate 301 v)))(fee:derives G(fields q len v))(norm:derives G(nf Q n u))
 (bs:derives G(Le(iterate 1100 v)(syntax_bound M)))(bn:derives G(Le(iterate 1100 v)(normal_bound M)))
 (run:derives G(next q n t a L len u))(use:use_pair G M n a t u(iterate 1100 v) Z):derives G Z.
Proof.
 eapply ex_elim;[exact run|].
 match goal with |-derives (?A::?C) _=>pose(J:=A::C);pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(h:=here C A)end.
 pose(k:=and_right _ _ _ (and_right _ _ _ h)).
 eapply (from_value J(rename_parameters S M)(rename_parameters S Q)(ren S q)(rn S v)(rn S n)(rn S t)(rn S a)(rn S u)(rn S len)(Var 0)_
    ltac:(lift m mm conditions_rename)ltac:(lift m mq conditions_rename)ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename)
    (sc_up _ _ _ _ _ m sa)(sc_up _ _ _ _ _ m st)(m _ nn)(m _ aa)(m _ tt0)ltac:(size_up m uu)ltac:(lift m fee fields_ren)
    ltac:(lift m norm ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(size_up m bs)ltac:(size_up m bn)
    (and_left _ _ _ h)(and_left _ _ _ k)(and_right _ _ _ k)).
 intros K f z d more cost rd;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite <- (iterate_rename 1100 v S),rename_term_comp in cost;rewrite ArithmeticSingleModelSelection.model_comp in rd;repeat rewrite rename_term_comp in rd.
 exact(use K _ z d (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)cost rd).
Qed.

Theorem at_digit G M Q q r v n t x u L steps endpoint H len index y Z
 (mm:derives G(conditions M))(mq:derives G(conditions Q))(fq:derives G(frame q))(fr:derives G(frame r))
 (sx0:sc G n x)(st:sc G(Succ n)t)(sy:sc G n y)(nn:derives G(Le n v))(xx:derives G(Le x v))(tt0:derives G(Le t v))
 (yy:derives G(Le y(iterate 650 v)))(uu:derives G(Le u(iterate 301 v)))(fee:derives G(fields q steps v))(norm:derives G(nf Q n u))
 (bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (run:derives G(next q n t x L steps u))(loc:derives G(pos r n x endpoint len H index y))
 (use:use_pair G M n y t u(iterate 1100 v) Z):derives G Z.
Proof.
 pose(small:=height_monotone 1100 1264 ltac:(lia) G v).
 eapply (at_firing G M Q q v n t x u L steps Z mm mq fq sx0 st nn xx tt0 uu fee norm
    (transitive _ _ _ _ small bs)(transitive _ _ _ _ small bn)run).
 intros J f z d m old before.
 eapply (ArithmeticFusedMarkedOperandHistory.at_digit J(rename_parameters f M)(ren f r)(rn f n)(rn f t)(rn f x)(rn f endpoint)
    (rn f len)(rn f H)(rn f index)(rn f y)z d(rn f u)_ ltac:(lift m mm conditions_rename)
    ltac:(lift m fr ArithmeticParallelPassObservation.frame_rename)(sc_up _ _ _ _ _ m sx0)(sc_up _ _ _ _ _ m st)
    before ltac:(lift m loc ArithmeticFusedMarkedOperandHistory.position_ren)).
 intros K g P a c more mp price receipt;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more). pose(fg:=fun i=>g(f i)).
 pose(v1:=rn fg v). pose(M1:=rename_parameters fg M).
 assert (cost:derives K(Le c(rn fg(iterate 1100 v)))).
 { eapply transitive;[exact price|pose proof(more _ old)as h;cbn [rename_formula] in h;rewrite rename_term_comp in h;exact h]. }
 repeat rewrite rename_term_comp in receipt.
 apply (use K fg a c both cost).
 eapply and_right;eapply (ArithmeticFusedPaidReadReturn.at_script K P M1 (iterate 650 v1)(iterate 1100 v1) (rn fg n)(rn fg y)(rn fg t)(rn fg u)a c
    mp ltac:(lift both mm conditions_rename)(sc_up _ _ _ _ _ both sy)(sc_up _ _ _ _ _ both st)).
 - eapply transitive;[exact(both _ nn)|apply increasing].
 - size_up both yy.
 - eapply transitive;[exact(both _ tt0)|apply increasing].
 - rewrite <-iterate_add;apply height_monotone;lia.
 - eapply transitive;[size_up both uu|apply height_monotone;lia].
 - rewrite iterate_rename in cost;exact cost.
 - rewrite <-iterate_add;size_up both bs.
 - rewrite <-iterate_add;size_up both bn.
 - exact receipt.
Qed.
End ArithmeticFusedPaidFiringRead.
Print Assumptions ArithmeticFusedPaidFiringRead.from_value.
Print Assumptions ArithmeticFusedPaidFiringRead.at_digit.
