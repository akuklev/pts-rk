(** A variable-headed copy cannot lead to a firing returning a lambda.
    The neutral-spine bound may include an independently sized source checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticUniformStampObservers ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineOffset ArithmeticFusedOccurrenceCopySpineSweep
 ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticRankedOccurrenceInduction ArithmeticDevelopedQueryPath ArithmeticDevelopedPathInvariant
 ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedInertPath.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation size:=ArithmeticFusedOccurrenceCopySpineDemand.carrier.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation edge:=ArithmeticLiftedPassRows.edge.
Local Abbreviation path:=ArithmeticDevelopedQueryPath.path. Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Definition test (_:nat->term)(_ _:term)t (_:term)D (_:term):=inert D t.
Definition predicate:=ArithmeticRankedOccurrenceInduction.Motive test
 (fun p d n t l i j=>ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded i t)(fun p q d n t l i j eq=>eq_refl)
 (fun p d n t l i j f=>ArithmeticFusedOccurrenceCopySpineClosed.inert_ren i t f)(fun p d n t l i j f=>ArithmeticFusedOccurrenceCopySpineClosed.inert_sub i t f).
Lemma offset G p D k a t u (k0:derives G(Le k D))(a0:derives G(Le a D))(u0:derives G(Le u D))
 (op:derives G(ArithmeticFusedOccurrenceCopyOffsetEdge.edge p k a t u))(sp:derives G(inert D t)):derives G(inert D u).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros K f R Z Y U T m b;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
 pose(got:=ArithmeticFusedOccurrenceCopyOffsetEdge.read K(ren f p) _ _ _ _ Y U
 (ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ b)(ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ b)
 (ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ b)(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b)
 ltac:(lift m op ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren)).
 eapply ArithmeticFusedOccurrenceCopySpineOffset.move;[exact(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b)|exact(m _ k0)|exact(m _ a0)|exact(m _ u0)|exact got|lift m sp ArithmeticFusedOccurrenceCopySpineClosed.inert_ren].
Qed.
Lemma stable G p q D (r:derives G(ready p q))(wide:derives G(Le(size p)D)):ArithmeticDevelopedPathInvariant.stable G predicate p D Zero.
Proof.
 intros J f m K g s bit v ranges op initial.
 pose proof(m _ wide)as w1;cbn[rename_formula]in w1;unfold size in w1;rewrite ArithmeticLiftedPassStorage.size_ren in w1.
 pose proof(v _ w1)as w2;cbn[rename_formula]in w2;rewrite ArithmeticLiftedPassStorage.size_ren in w2.
 pose proof(m _ r)as m1;rewrite ArithmeticLiftedPassStorage.ready_ren in m1.
 pose proof(v _ m1)as m2;rewrite ArithmeticLiftedPassStorage.ready_ren in m2.
 pose(P:=ren g(ren f p)).
 pose(room:=fun k(h:k<7)=>transitive K _ _ _ (ranges k h)(transitive K _ _ _ (ArithmeticLiftedPassRows.rank_room K P)w2)).
 destruct bit.
 - eapply(offset K P(rn g(rn f D))(s 5)(s 6)(s 1)(s 4));[exact(room 5 ltac:(lia))|exact(room 6 ltac:(lia))|exact(room 4 ltac:(lia))|eapply and_left;do 2 eapply and_right;exact op|exact initial].
 - eapply(ArithmeticFusedOccurrenceCopySpineSweep.move K(rn g(rn f D))(ArithmeticLiftedPassStorage.fields P)(s 0)(s 1)(s 2)(s 4)(s 5));
   [do 3 eapply and_right;exact m2|exact w2|eapply and_left;exact op|exact initial].
Qed.
Theorem excludes G p q D n t l m u a y b (r:derives G(ready p q))(wide:derives G(Le(size p)D))
 (old:bounds G p n t l)(now:bounds G p m u a)(reach:derives G(path p(code n t l)(code m u a)))
 (fired:derives G(edge p m u a y b))(lam:derives G(shape true y)):derives G(Not(inert D t)).
Proof.
 apply imp_intro;match goal with |-derives (?H::?K) _=>pose(J:=H::K)end.
 pose(last:=ArithmeticDevelopedPathInvariant.along J predicate p D Zero n t l m u a
 ltac:(destruct old as [[bn bt] bl];repeat split;apply under;assumption)ltac:(destruct now as [[bn bt] bl];repeat split;apply under;assumption)
 (under _ _ _ reach)(here _ _)(stable J p q D(under _ _ _ r)(under _ _ _ wide))).
 pose(output:=ArithmeticFusedOccurrenceCopySpineSweep.move J D(ArithmeticLiftedPassStorage.fields p)m u a y b
 (under _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r))))(under _ _ _ wide)(under _ _ _ fired)last).
 exact(imp_elim _ _ _ (ArithmeticFusedOccurrenceCopySpineClosed.no_lambda J D y output)(under _ _ _ lam)).
Qed.
End ArithmeticDevelopedInertPath.
Print Assumptions ArithmeticDevelopedInertPath.excludes.
