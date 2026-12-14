From SubstitutionBinders Require Import Ops.
From OperandOffset Require OffsetFacts.
From OperandFrameWork Require External.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftBridge ArithmeticOffsetShiftCoherenceSetup
 ArithmeticOffsetShiftTotality ArithmeticOffsetShiftProgram ArithmeticRawSubstitutionCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
(** A named Shift in the input checker determines the result of the unit
    offset operation in every allocated weakening world. *)
Theorem named G e k n t x (w:derives G(World.ready e)) (one:derives G(Le(Succ Zero)(e 0)))
  (cutoff:derives G(Le k n)) (scope:derives G(old e Scope[n;t])) (shift:derives G(old e Shift[k;t;x])) :
 derives G(fact(e 13)(Succ(e 11)) Shift[k;Succ Zero;t;x]).
Proof.
 pose(cfg:=and_left _ _ _ w). pose(P:=OffsetFacts.wide e).
 pose(conditions:=OffsetFacts.wider G e w).
 pose(m:=ArithmeticRawSubstitutionSetup.source_model _ (LiveFrames.config e) cfg).
 pose(cap:=ArithmeticRawSubstitutionSetup.offset_capacity _ (LiveFrames.config e) cfg).
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G (e 0)(e 1)(e 11)(e 12)(e 13)
   (Succ Zero)n k t m (ArithmeticOffsetShiftCoherenceSetup.original_model _ P conditions)
   (ArithmeticOffsetShiftCoherenceSetup.offset_model _ P conditions) cap one cutoff scope)|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 match goal with |- derives (?H::?C) _ => pose(mv:=ArithmeticSourceModelWitnesses.under_binder G H);
    pose(row:=and_right _ _ _ (and_right _ _ _ (here C H))) end.
 pose(ee:=acted S e).
 assert(ww:derives _ (World.ready ee)) by (pose proof(mv _ w) as z;rewrite World.ready_ren in z;exact z).
 pose(cc:=and_left _ _ _ ww).
 pose(mm:=ArithmeticRawSubstitutionSetup.source_model _ (LiveFrames.config ee) cc).
 pose(bb:=ArithmeticRawSubstitutionSetup.offset_capacity _ (LiveFrames.config ee) cc).
 pose proof(mv _ scope) as sc;rewrite fact_rename in sc.
 pose proof(mv _ shift) as sh;rewrite fact_rename in sh.
 pose(actual:=ArithmeticOffsetShiftBridge.one_shift _ (OffsetFacts.wide ee) (ee 0)(ee 1)
   (rn S n)(rn S k)(rn S t)(Var 0) (OffsetFacts.wider _ _ ww) mm bb (mv _ cutoff) sc row).
 pose(eq:=ArithmeticShiftFunctionality.shift_unique _ (ee 2)(ee 3) _ _ _ _ ltac:(slot 2 ww)
   actual (External.old_at _ _ _ _ ww sh)).
 eapply ArithmeticFactTransport.transport;[|exact row].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact eq|exact tt]]]].
Qed.
Print Assumptions named.
