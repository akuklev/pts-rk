(** Induction on the observed head-path length. The path and its weak steps
    may use larger tables. The residual read always belongs to Q. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticHeadPathFront ArithmeticHeadPathReadbackSyntax
 ArithmeticFusedExternalWeakRead ArithmeticReadbackHeadForward ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticHereditaryNormalSetup
 ArithmeticFactTransport ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticSourceModelWitnesses
 ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticDomainDeductions ArithmeticFormulaActions.
Module ArithmeticFusedExternalHeadRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticHeadPathReadbackSyntax.ArithmeticHeadPathReadbackSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation step Y n t w s:=(ArithmeticNormalizedFacts.fact(normal_table Y)(Succ(normal_bound Y))ArithmeticNormalizedProgram.WeakTarget[n;t;w;s]).
Local Abbreviation head Y P H:=(ArithmeticHeadPathProgram.model P(normal_table Y)(Succ(normal_bound Y))H).
Local Abbreviation path:=ArithmeticHeadPathProgram.fact. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation out Q:=(result(normal_bound Q)(normal_table Q)).
Local Abbreviation row P H Q:=(at_code P H(normal_bound Q)(normal_table Q)).
Local Abbreviation pred P H Q:=(property P H(normal_bound Q)(normal_table Q)).
Local Ltac lift m h law:=let l:=fresh in pose proof(m _ h)as l;unfold raise in l;rewrite law in l;exact l.
Lemma advance G Q Y P H n t w s j u d v (qy:derives G(inc Q Y))(hw:derives G(step Y n t w s))(rd:derives G(read Q n t d v))
 (prev:derives G(row P H Q j))(hp:derives G(path P H n s j u)):derives G(out Q n u(Succ j)d v).
Proof.
 eapply ex_elim;[exact(ArithmeticFusedExternalWeakRead.forward G Q Y n t w s d v qy hw rd)|].
 unfold shift_formula;rewrite result_rename.
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(r:=and_right _ _ _ (here C A))end.
 eapply ArithmeticHeadPathReadbackSyntax.successor;[exact(and_left _ _ _ r)|].
 eapply use_at;[lift m prev at_rename|lift m hp ArithmeticHeadPathProgram.fact_rename|exact(and_right _ _ _ r)].
Qed.
Lemma point G Q Y P H j n t u d v (qy:derives G(inc Q Y))(mh:derives G(head Y P H))
 (ih:derives G(before(pred P H Q)j))(hp:derives G(path P H n t j u))(rd:derives G(read Q n t d v)):derives G(out Q n u j d v).
Proof.
 eapply or_elim;[exact(ArithmeticHeadPathFront.front G P H(normal_table Y)(Succ(normal_bound Y))n t j u mh hp)| |].
 - match goal with |-derives (?A::?C) _=>pose(eq0:=here C A) end.
   eapply count_equal;[apply symmetry;exact(and_left _ _ _ eq0)|apply identity].
   eapply ArithmeticFactTransport.transport;[|apply under;exact rd];repeat first[split|exact tt|apply eq_reflexivity|exact(and_right _ _ _ eq0)].
 - eapply(eliminate 3);[|apply here]. unfold raise;rewrite result_rename.
   match goal with |-derives (?A::?C) _=>
    pose(J:=A::C);pose(pos:=ArithmeticHeadPathFront.positive P H(normal_table Y)(Succ(normal_bound Y))n t j u);pose(m0:=ArithmeticSourceModelWitnesses.under_block 3 (pos::G) P A);pose(m:=fun F (p:derives G F)=>m0 _ (under _ _ _ p));
    pose(front:=here C A);pose(f:=fun i=>3+i)end.
   pose(sm:=right_equality _ _ _ _ (symmetry _ _ _ (and_left _ _ _ front))(reflexive J(Succ(Var 0)))).
   eapply count_equal;[apply symmetry;exact(and_left _ _ _ front)|].
   eapply(advance J(rename_parameters f Q)(rename_parameters f Y)(rn f P)(rn f H)(rn f n)(rn f t)(Var 1)(Var 2)(Var 0)(rn f u)(rn f d)(rn f v)).
   + lift m qy ArithmeticTypedSourceTransfer.includes_rename.
   + exact(and_right _ _ _ (and_right _ _ _ front)).
   + lift m rd ArithmeticTypedSourcePackets.read_rename.
   + pose proof(m _ ih)as prev;unfold raise in prev;rewrite before_rename,property_rename in prev;eapply prior_value;[exact prev|exact sm].
   + exact(and_left _ _ _ (and_right _ _ _ front)).
Qed.
Lemma at_step G Q Y P H j (qy:derives G(inc Q Y))(mh:derives G(head Y P H))
 (ih:derives G(before(pred P H Q)j)):derives G(row P H Q j).
Proof.
 pose(B:=Add P(normal_bound Q));pose(f:=fun i=>5+i).
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 match goal with |-derives (?A::?C::?K) _=>
 pose(m:=fun F (p:derives G F)=>under _ A _ (under _ C _ (push 5 B G F p)))end.
 eapply(point _ (rename_parameters f Q)(rename_parameters f Y)(rn f P)(rn f H)(rn f j));
 [lift m qy ArithmeticTypedSourceTransfer.includes_rename|lift m mh ArithmeticHeadPathProgram.model_rename| |apply under,here|apply here].
 pose proof(m _ ih)as ih1;unfold raise in ih1;rewrite before_rename,property_rename in ih1;exact ih1.
Qed.
Theorem forward G Q Y P H n t j u d v (qy:derives G(inc Q Y))(mh:derives G(head Y P H))
 (hp:derives G(path P H n t j u))(rd:derives G(read Q n t d v)):derives G(out Q n u j d v).
Proof.
 assert(all:derives G(All(pred P H Q))).
 {apply course_of_values;[apply at_bounded|apply all_intro,imp_intro].
  match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A)end.
  eapply(at_step _ (rename_parameters S Q)(rename_parameters S Y)(rn S P)(rn S H)(Var 0));
  [lift m qy ArithmeticTypedSourceTransfer.includes_rename|lift m mh ArithmeticHeadPathProgram.model_rename|exact(eq_rect _ (fun F=>derives _ F)(here _ _)_ (past_property P H(normal_bound Q)(normal_table Q)))]. }
 pose proof(all_elim _ _ j all)as at0;rewrite property_inst in at0;exact(use_at _ _ _ _ _ _ _ _ _ _ _ at0 hp rd).
Qed.
End ArithmeticFusedExternalHeadRead.
Print Assumptions ArithmeticFusedExternalHeadRead.forward.
