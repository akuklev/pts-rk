(** A physical read of a weakened operand yields a genuine parent read
    with a certificate no larger than the observed one. Its endpoint
    weakens to the observed endpoint in the original Shift relation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets
 ArithmeticFusedResidentDeletionInduction ArithmeticFusedResidentDeletionTables ArithmeticFusedResidentDeletionSteps ArithmeticFusedResidentScriptBounds
 ArithmeticFusedResidentReadShiftAgreement ArithmeticShiftCancellation ArithmeticFactTransport ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint.
Module ArithmeticFusedResidentPhysicalDeletion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation filler:=(unary TSort(nc 0)).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation mod W R:=(model W R(Succ W)).
Local Abbreviation sh W R k t x:=(fact R(Succ W)Shift[k;t;x]). Local Abbreviation sub W R k t x:=(fact R(Succ W)Substitute[k;filler;t;x]).
Local Abbreviation receipt:=ArithmeticFusedResidentScriptBounds.receipt. Local Abbreviation tables:=ArithmeticFusedResidentDeletionTables.tables.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma at_output G P M W R N B T n k old t d H y (tab:tables G P M W R N)(mt:derives G(mod B T))
 (index:derives G(Le k n))(shift:derives G(sh B T k old t))(observed:derives G(read P(Succ n)t d H))(last:derives G(sub W R k H y)):
 derives G(receipt true M n old d y).
Proof.
 eapply(ArithmeticFusedResidentDeletionTables.compute tab true n k t d H _ index observed);intros J g a m first.
 pose(tb:=ArithmeticFusedResidentDeletionTables.later _ _ _ _ _ _ _ _ m tab).
 pose(eq0:=ArithmeticShiftCancellation.cross_model J(rn g B)(rn g T)(rn g W)(rn g R)(rn g k)filler(rn g old)(rn g t)a
 ltac:(lift m mt model_rename)(ArithmeticFusedResidentDeletionTables.original tb)ltac:(lift m shift fact_rename)first).
 assert(sx:derives J(sub(rn g W)(rn g R)(rn g k)(rn g t)(rn g old)))by(eapply ArithmeticFactTransport.transport;[|exact first];eqs).
 pose proof(all_elim J _ (rn g d)(ArithmeticFusedResidentDeletionSteps.all _ _ _ _ _ _ tb))as levels.
 rewrite ArithmeticFusedResidentDeletionInduction.inst_row in levels.
 rewrite ArithmeticFusedResidentScriptBounds.receipt_ren.
 eapply(ArithmeticFusedResidentDeletionInduction.apply_at _ true _ _ _ _ _ _ _ (rn g H)(rn g k)_ _ levels).
 apply and_intro;[lift m observed ArithmeticTypedSourcePackets.read_rename|apply and_intro;[exact(m _ index)|apply and_intro;[exact sx|lift m last fact_rename]]].
Qed.

Definition result G n k old d H Z:=forall J g M B T e y,mv G J g->derives J(conditions M)->derives J(mod B T)->
 derives J(sh B T(rn g k)y(rn g H))->derives J(Le e(rn g d))->derives J(read M(rn g n)(rn g old)e y)->derives J(rename_formula g Z).
Lemma later G n k old d H Z J g (m:mv G J g)(go:result G n k old d H Z):
 result J(rn g n)(rn g k)(rn g old)(rn g d)(rn g H)(rename_formula g Z).
Proof. intros L f M B T e y more mm mr edge le0 rd;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite !rename_term_comp in rd,edge;rewrite rename_term_comp in le0.
 exact(go L _ M B T e y(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)mm mr edge le0 rd). Qed.

Lemma finish G P M B T n k old t d H y Z (mp:derives G(conditions P))(mm:derives G(conditions M))(mt:derives G(mod B T))
 (fit:derives G(Le k n))(shift:derives G(sh B T k old t))(phy:derives G(read P(Succ n)t d H))
 (out:derives G(receipt true M n old d y))(go:result G n k old d H Z):derives G Z.
Proof.
 eapply(ArithmeticFusedResidentScriptBounds.use _ _ _ _ _ _ _ _ out);intros J g e m bound rd.
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters g M))).
 eapply(ArithmeticFusedResidentReadShiftAgreement.observe J(rename_parameters g P)(rename_parameters g M)(rn g B)(rn g T)(rn g n)(rn g k)(rn g old)(rn g t)e(rn g y)(rn g d)(rn g H)(rename_formula g Z)
 ltac:(lift m mp conditions_rename)cfg ltac:(lift m mt model_rename)(m _ fit)ltac:(lift m shift fact_rename)rd ltac:(lift m phy ArithmeticTypedSourcePackets.read_rename)).
 intros L f W R more mr edge.
 exact(later _ _ _ _ _ _ _ _ _ m go L f(rename_parameters f(rename_parameters g M))W R(rn f e)(rn f(rn g y))more
 ltac:(lift more cfg conditions_rename)mr edge(more _ bound)ltac:(lift more rd ArithmeticFusedResidentScriptBounds.read_ren)).
Qed.
Lemma at_tables G P M W R N B T n k old t d H Z (tab:tables G P M W R N)(mt:derives G(mod B T))
 (fit:derives G(Le k n))(shift:derives G(sh B T k old t))(phy:derives G(read P(Succ n)t d H))(go:result G n k old d H Z):derives G Z.
Proof.
 eapply(ArithmeticFusedResidentDeletionTables.compute_endpoint tab true true n k t d H Z fit phy);intros J g y m last.
 pose(tb:=ArithmeticFusedResidentDeletionTables.later _ _ _ _ _ _ _ _ m tab).
 pose(tr:=ltac:(lift m mt model_rename):derives J(mod(rn g B)(rn g T))).
 pose(s:=ltac:(lift m shift fact_rename):derives J(sh(rn g B)(rn g T)(rn g k)(rn g old)(rn g t))).
 pose(rd:=ltac:(lift m phy ArithmeticTypedSourcePackets.read_rename):derives J(read(rename_parameters g P)(Succ(rn g n))(rn g t)(rn g d)(rn g H))).
 exact(finish _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticFusedResidentDeletionTables.source tb)(ArithmeticFusedResidentDeletionTables.target tb)tr(m _ fit)s rd
 (at_output _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tb tr(m _ fit)s rd last)(later _ _ _ _ _ _ _ _ _ m go)).
Qed.
Theorem from_read G P B T n k old t d H Z (mp:derives G(conditions P))(mt:derives G(mod B T))
 (fit:derives G(Le k n))(shift:derives G(sh B T k old t))(phy:derives G(read P(Succ n)t d H))(go:result G n k old d H Z):derives G Z.
Proof.
 eapply(ArithmeticFusedResidentDeletionTables.choose G P Z mp);intros J g M W R N m tab.
 eapply(at_tables J(rename_parameters g P)M W R N(rn g B)(rn g T)(rn g n)(rn g k)(rn g old)(rn g t)(rn g d)(rn g H)(rename_formula g Z)tab);
 [lift m mt model_rename|exact(m _ fit)|lift m shift fact_rename|lift m phy ArithmeticTypedSourcePackets.read_rename|exact(later _ _ _ _ _ _ _ _ _ m go)].
Qed.
End ArithmeticFusedResidentPhysicalDeletion.
Print Assumptions ArithmeticFusedResidentPhysicalDeletion.from_read.
