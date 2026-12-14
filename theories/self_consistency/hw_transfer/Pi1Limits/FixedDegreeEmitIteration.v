From PTSrk.SelfConsistency Require Import ArithmeticSerializationBounds ArithmeticSerializationStructural ArithmeticCallBounds
 ArithmeticSourceModelWitnesses ArithmeticPairEnvelope.
From Pi1Limits Require Export FixedDegreeEmitFrame.
Local Abbreviation rn:=rename_term.
Local Abbreviation call:=RoundLogic.call.
Local Abbreviation key:=FixedDegreeEmitNode.key.
Local Abbreviation app:=FixedDegreeEmitNode.full.
Local Abbreviation L0:=and_left. Local Abbreviation R0:=and_right.
Lemma visible A G e i t (r:ready A G e)(inside:derives G(Le i(e 0)))(fits:derives G(level(e 7)i t)):
 derives G(Le t(e 1)).
Proof. eapply transitive;[apply FixedDegreeEmitGrowth.see,fits|].
 eapply transitive;[apply FixedDegreeEmitGrowth.mono,inside|exact(top r)]. Qed.
Lemma advance A : FixedDegreeEmitLoop.step_rule (ready A) edge (label A).
Proof.
 intros G e i x Z r inside h use;eapply (read _ _ _ _ _ _ h).
 intros J f mv m q row.
 pose (ee:=mapped(rn f)e);pose(r0:=move A _ _ _ mv _ r).
 pose (ii:=rn f i);pose(xx:=rn f x).
 pose proof(mv _ inside) as next;change(derives J(Le(Succ ii)(ee 0)))in next.
 pose(prev:=ArithmeticCallBounds.forget_successor _ _ _ next).
 change (derives J(live A ee ii xx m q))in row.
 pose(xf:=L0 _ _ _ row);pose(mf:=L0 _ _ _(R0 _ _ _ row));pose(qf:=L0 _ _ _(R0 _ _ _(R0 _ _ _ row))).
 pose (rr:=R0 _ _ _(R0 _ _ _(R0 _ _ _ row)));pose(old:=L0 _ _ _ rr);pose(aux:=R0 _ _ _ rr).
 pose (S0:=fun j=>static J (ee 7) _ ii (fixed_inputs r0 j)).
 pose (nx:=on_app J (ee 7) ii (ee 3) xx (small r0) (S0 1) xf).
 pose (nm:=on_app J (ee 7) ii (ee 4) m (small r0) (S0 2) mf).
 assert(nq:derives J(level(ee 7)(Succ ii)(key(Aterm A)(ee 3)(ee 5)xx q))).
 { apply on_key;[exact(small r0)|intros [|[|[|[|[|j]]]]];first[exact(S0 0)|exact(S0 1)|exact(S0 3)|exact xf|exact qf]]. }
 pose(oldfit:=visible _ _ _ _ _ r0 prev xf).
 assert(paid:widths J(bank ee)(FixedDegreeEmitNode.bill (ee 6)(Aterm A)(ee 3)(ee 4)(ee 5)xx m q)).
 { intros j hj;eapply transitive;[apply pay_node|exact(writer r0 j hj)].
   intros [|[|[|[|[|[|[|[|k0]]]]]]]];apply(visible _ _ _ _ _ r0 prev);
   first[exact(S0 4)|exact(S0 0)|exact(S0 1)|exact(S0 2)|exact(S0 3)|exact xf|exact mf|exact qf]. }
 assert(code:derives J(rawrow Code[xx](bank ee))).
 { apply ArithmeticSerializationStructural.certificate_code;[exact(rawmodel _ _ (models r0))|
 eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone,oldfit|exact(coder r0)]|exact(L0 _ _ _ aux)]. }
 pose(family:=FixedDegreeEmitCut.cut (PassMachine.full A) J (bank ee 0)(bank ee 1)xx
 (rawmodel _ _ (models r0))(transitive _ _ _ _ (cut_mono _ _ _ _ oldfit)(cutter r0))code(R0 _ _ _ aux)).
 destruct(FixedDegreeEmitNode.write J (bank ee)(ee 6)(Aterm A)(ee 3)(ee 4)(ee 5)xx m q
 (models r0)paid(func r0)old(cert r0)aux(numrow r0)(maxrow r0)family) as [out ex].
 apply(use J f mv (app(ee 3)xx)).
 - exact(visible _ _ _ _ _ r0 next nx).
 - rewrite edge_exact;apply eq_reflexivity.
 - eapply put;[exact(visible _ _ _ _ _ r0 next nm)|exact(visible _ _ _ _ _ r0 next nq)|].
   exact(and_intro _ _ _ nx(and_intro _ _ _ nm(and_intro _ _ _ nq(and_intro _ _ _ out ex)))).
Qed.
Print Assumptions advance.
