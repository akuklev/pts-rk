(** Invert a read in its original checker when a larger observer records a
    weak step. Only the weak-target comparison needs the larger tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion
 ArithmeticAtomicWeakExclusion ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticWeakFunctionality
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornActions ArithmeticReadbackLambdaCases ArithmeticFactTransport
 ArithmeticReadbackHeadForward ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticBinaryConstructors.
Module ArithmeticFusedExternalWeakRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation aux Q op xs:=(ArithmeticNormalizedFacts.fact(normal_table Q)(Succ(normal_bound Q))op xs).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation step Q n t w s:=(aux Q WeakTarget[n;t;w;s]).
Local Abbreviation out Q n s d v:=(ArithmeticReadbackHeadForward.result(normal_bound Q)(normal_table Q)n s d v).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Section Read.
Variables (G:list formula)(Q Y:parameters)(n t w s d v:term).
Hypotheses (qy:derives G(inc Q Y))(weak:derives G(step Y n t w s)).
Local Abbreviation side cl:=(branch cl G(normal_bound Q)(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(query ReadN[n;t;d;v])(out Q n s d v)).
Local Ltac world k:=
 match goal with |-derives (?A::?C) _=>
 pose(f:=fun i=>k+i);pose(J:=A::C);pose(m:=ArithmeticSourceModelWitnesses.under_block k G(normal_bound Q)A);
 pose(K:=rename_parameters f Q);pose(Z:=rename_parameters f Y);
 pose(iq:=ltac:(lift m qy ArithmeticTypedSourceTransfer.includes_rename):derives J(inc K Z));
 pose(w0:=ltac:(lift m weak ArithmeticNormalizedFacts.fact_rename):derives J(step Z(rn f n)(rn f t)(rn f w)(rn f s)));
 pose(models:=and_left _ _ _ (and_right _ _ _ iq));pose(mt:=and_right _ _ _ models);pose(mr:=and_left _ _ _ models) end.
Local Ltac args cl xs:=
 match goal with |-derives ?ctx _=>pose(ar:=fun i=>argument ctx cl(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(slot ReadN)xs[n;t;d;v]i eq_refl(here _ _));
 pose(en:=ar 0);pose(et:=ar 1);pose(ed:=ar 2);pose(ev:=ar 3) end.
Local Ltac child cl i op xs:=
 match goal with |-derives ?ctx _=>exact(recursive_premise ctx cl(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(query ReadN[n;t;d;v])i(slot op)xs ltac:(cbn;lia)eq_refl(here _ _)) end.
Lemma atomic:side read_atomic.
Proof.
 unfold side,branch;apply false_elim;world 4;args read_atomic [Var 0;Var 1;unary CVar(Var 2);Var 3].
 eapply ArithmeticAtomicWeakExclusion.atomic_no_weak;[exact mt| |exact w0].
 eapply(ArithmeticTypedSourceTransfer.auxiliary J K Z ReadA [rn f n;rn f t;Var 2;Var 3] iq).
 eapply ArithmeticFactTransport.transport;[|child read_atomic 0 ReadA [Var 0;Var 1;Var 2;Var 3]];eqs.
Qed.
Lemma lambda:side read_lambda.
Proof.
 unfold side,branch;apply false_elim;world 7;args read_lambda [Var 0;binary TLam(Var 1)(Var 2);binary CAbstraction(Var 3)(Var 4);binary TLam(Var 5)(Var 6)].
 eapply ArithmeticNormalizedInversion.weak_no_lambda;[exact mt|].
 eapply ArithmeticFactTransport.transport;[|exact w0];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact et].
Qed.
Lemma expand:side read_expand.
Proof.
 unfold side,branch,raise;rewrite ArithmeticReadbackHeadForward.result_rename;world 6;args read_expand [Var 0;Var 1;binary CConversion(Var 2)(Var 3);Var 4].
 assert(ws:derives J(step K(rn f n)(rn f t)(Var 2)(Var 5))).
 {eapply ArithmeticFactTransport.transport;[|child read_expand 0 WeakTarget [Var 0;Var 1;Var 2;Var 5]];eqs. }
 pose(target:=ArithmeticWeakFunctionality.weak_unique J(normal_bound Z)(syntax_bound Z)(syntax_table Z)(normal_table Z)(rn f n)(rn f t)(Var 2)(rn f w)(Var 5)(rn f s)
 mr mt(ArithmeticTypedSourceTransfer.auxiliary _ _ _ _ _ iq ws)w0).
 eapply(ArithmeticReadbackHeadForward.introduce _ _ _ _ _ _ _ (Var 3)).
 - eapply right_equality;[exact ed|apply ArithmeticBinaryConstructors.second_bound].
 - eapply ArithmeticFactTransport.transport;[|child read_expand 1 ReadN [Var 0;Var 5;Var 3;Var 4]];eqs.
Qed.
Theorem forward (rd:derives G(read Q n t d v)):derives G(out Q n s d v).
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact(and_right _ _ _ (and_left _ _ _ qy))|exact rd].
 split;[exact atomic|split;[exact lambda|split;[exact expand|exact tt]]].
Qed.
End Read.
End ArithmeticFusedExternalWeakRead.
Print Assumptions ArithmeticFusedExternalWeakRead.forward.
