(** For a selected variable body the two weakenings commute. The original
    caller consequently has the same classifier as its argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticShiftCommutation ArithmeticShiftTotality
 ArithmeticShiftOutputSyntax ArithmeticShiftHeadRecovery ArithmeticShiftEnvelopes ArithmeticDevelopedCertifiedShift ArithmeticFusedZeroSelection ArithmeticSourceModelWitnesses
 ArithmeticTypedModelSyntax ArithmeticHereditaryNormalSetup ArithmeticProjectedRawInput ArithmeticDevelopedCallerReturnFormation
 ArithmeticDevelopedSelectedQueryReturn ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticBoundedClauseSyntax ArithmeticFormulaActions.
Module ArithmeticDevelopedSelectedClassifierSquare.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation named:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation size:=ArithmeticDevelopedCertifiedShift.size.
Local Abbreviation link W R k A U:=(fact R(Succ W)Shift[k;A;U]).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation src:=ArithmeticOriginalApplicationOccurrences.origin.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Lemma in_table G W R k A U (mr:derives G(model W R(Succ W)))(space:derives G(Le(size k A U)W))(old:derives G(named k A U)):
 derives G(link W R k A U).
Proof.
 eapply(ArithmeticDevelopedCertifiedShift.open_witness G k A U _ old);intros J f S more paid;rewrite fact_rename.
 pose proof(more _ space)as fit;cbn[rename_formula]in fit;rewrite ArithmeticDevelopedCertifiedShift.size_ren in fit.
 eapply(ArithmeticShiftHeadRecovery.recover J _ S(rn f W)(rn f R)(invoke Shift[rn f k;rn f A;rn f U])_ _ _);
 [exact(and_left _ _ _ paid)|lift more mr model_rename|exact fit|exact(and_right _ _ _ paid)|apply reflexive].
Qed.
Lemma close_square G W R n k A U C V (mr:derives G(model W R(Succ W)))
 (a:derives G(link W R k A U))(b:derives G(link W R Zero A C))(c:derives G(link W R(Succ k)C V))
 (allocated:derives G(ArithmeticShiftOutputSyntax.certificate W R n Zero U)):derives G(named Zero U V).
Proof.
 eapply ex_elim;[exact allocated|].
 unfold shift_formula;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
 match goal with |-derives (?P::?K) _=>pose(J:=P::K);pose(m:=fun t (h:derives G t)=>under K P _ (renaming G t S h))end.
 assert(h:derives J(link(rn S W)(rn S R)Zero(rn S U)(Var 0)))by(exact(and_right _ _ _ (and_right _ _ _ (here _ _)))).
 assert(md:derives J(model(rn S W)(rn S R)(Succ(rn S W))))by(lift m mr model_rename).
 pose(same:=ArithmeticShiftCommutation.shift_commute J(rn S W)(rn S R)(rn S k)Zero(rn S A)(rn S U)(rn S C)(Var 0)(rn S V)md(zero _ _)
  ltac:(lift m a fact_rename)h ltac:(lift m b fact_rename)ltac:(lift m c fact_rename)).
 eapply(ArithmeticDevelopedCertifiedShift.record J(rn S W)(rn S R)Zero(rn S U)(rn S V)md).
 eapply ArithmeticFactTransport.transport;[|exact h];eqs.
Qed.
Theorem commute G n k A U C V (scoped:sc G n U)(domain:derives G(named k A U))(body:derives G(named Zero A C))(codomain:derives G(named(Succ k)C V)):derives G(named Zero U V).
Proof.
 destruct scoped as [B [S0 [mb checked]]].
 pose(cap:=ArithmeticFusedZeroSelection.sum[ArithmeticShiftEnvelopes.limit B;size k A U;size Zero A C;size(Succ k)C V]).
 eapply(ArithmeticSourceModelWitnesses.with_model G cap);intros J f R N T H more _ _ _ _ mp;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
 pose(P:=ArithmeticTypedModelSyntax.instance(rn f cap)R N T H);pose(W:=syntax_bound P);pose(T0:=syntax_table P).
 pose(mr:=original_model J P mp).
 assert(bound:forall t,derives G(Le t cap)->derives J(Le(rn f t)W))by(intros t low;eapply transitive;[exact(more _ low)|apply ArithmeticTypedModelSyntax.syntax_cover]).
 assert(size0:forall k0 t u,derives G(Le(size k0 t u)cap)->derives J(Le(size(rn f k0)(rn f t)(rn f u))W))by(intros k0 t u old;rewrite <-ArithmeticDevelopedCertifiedShift.size_ren;exact(bound _ old)).
 assert(room:derives J(Le(ArithmeticShiftEnvelopes.limit(rn f B))W))by(rewrite <-ArithmeticShiftEnvelopes.limit_rename;apply bound;unfold cap;ArithmeticFusedZeroSelection.pick).
 eapply(close_square J W T0(rn f n)(rn f k)(rn f A)(rn f U)(rn f C)(rn f V)mr).
 - apply(in_table _ _ _ _ _ _ mr(size0 k A U ltac:(unfold cap;ArithmeticFusedZeroSelection.pick)));lift more domain ArithmeticDevelopedCertifiedShift.witness_ren.
 - apply(in_table _ _ _ _ _ _ mr(size0 Zero A C ltac:(unfold cap;ArithmeticFusedZeroSelection.pick)));lift more body ArithmeticDevelopedCertifiedShift.witness_ren.
 - apply(in_table _ _ _ _ _ _ mr(size0(Succ k)C V ltac:(unfold cap;ArithmeticFusedZeroSelection.pick)));lift more codomain ArithmeticDevelopedCertifiedShift.witness_ren.
 - eapply(ArithmeticShiftTotality.shift_total J(rn f B)(rn f S0)W T0(rn f n)Zero(rn f U));[lift more mb model_rename|exact mr|exact room|apply zero|lift more checked fact_rename].
Qed.
Theorem at_product G n k A C U V (scope0:sc G n U)(body:derives G(named Zero A C))(product:derives G(named k(pi A C)(pi U V))):
 derives G(named Zero U V).
Proof.
 eapply(ArithmeticDevelopedCallerReturnFormation.shifted_product G k A C(pi U V)_ product);intros J f U0 V0 more prod dl dr.
 rewrite ArithmeticDevelopedCertifiedShift.witness_ren;rewrite ArithmeticBinaryConstructors.binary_rename in prod.
 pose(eu:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ prod);pose(ev:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ prod).
 eapply(commute J(rn f n)(rn f k)(rn f A)(rn f U)(rn f C)(rn f V)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more scope0)).
 - eapply(ArithmeticDevelopedCertifiedShift.open_witness J(rn f k)(rn f A)U0 _ dl);intros K g R m row0;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
   eapply(ArithmeticDevelopedCertifiedShift.record K _ R _ _ _ (and_left _ _ _ row0));pose(e:=m _ eu);eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ row0)];eqs.
 - lift more body ArithmeticDevelopedCertifiedShift.witness_ren.
 - eapply(ArithmeticDevelopedCertifiedShift.open_witness J(Succ(rn f k))(rn f C)V0 _ dr);intros K g R m row0;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
   eapply(ArithmeticDevelopedCertifiedShift.record K _ R _ _ _ (and_left _ _ _ row0));pose(e:=m _ ev);eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ row0)];eqs.
Qed.
End ArithmeticDevelopedSelectedClassifierSquare.
Print Assumptions ArithmeticDevelopedSelectedClassifierSquare.at_product.
