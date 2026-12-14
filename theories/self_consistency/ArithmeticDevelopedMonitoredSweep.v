(** A source-query monitor only adds an obligation on completed edges.
    The same strict syntax prefix can therefore replay the booked sweep. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticSourceModelWitnesses ArithmeticRankedOccurrenceInduction
 ArithmeticUniformSweepInduction ArithmeticUniformSweepWitness ArithmeticDevelopedPhysicalQueryMotive
 ArithmeticDevelopedSweepPredecessor ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDomainSyntax.
Module ArithmeticDevelopedMonitoredSweep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation mon := ArithmeticDevelopedPhysicalQueryMotive.monitor.
Local Abbreviation action := ArithmeticUniformSweepInduction.action.
Local Abbreviation motive := ArithmeticUniformSweepInduction.motive.
Local Abbreviation prefix := ArithmeticDevelopedSweepPredecessor.prefix.
Local Abbreviation rr := ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rn := rename_term.
Section Monitor.
Context {A X Z P w K Y addr D depth k arg} (M := mon A X Z P w K Y addr D depth k arg).

Lemma forget_action G e d n t l g h (earlier:derives G (action M e d n t l g h)):
 derives G (action A e d n t l g h).
Proof.
 apply ArithmeticUniformSweepInduction.build;intros J f more u ask.
 pose proof (more _ earlier) as row.
 change (derives J (rename_formula f (ArithmeticRankedOccurrenceInduction.test (motive M) e d n t l g h))) in row.
 rewrite ArithmeticRankedOccurrenceInduction.test_rename in row.
 pose (start:=and_left _ _ _ (and_right _ _ _ ask)).
 pose (entered:=ArithmeticDevelopedPhysicalQueryMotive.enter J A X Z P w K Y addr D depth k arg _ _ _ _ _ _ (and_right _ _ _ start)).
 pose (run:=ArithmeticUniformSweepInduction.use J M (rr f e) _ _ _ _ _ _ u row
   (and_intro _ _ _ (and_left _ _ _ ask) (and_intro _ _ _ (and_intro _ _ _ (and_left _ _ _ start) entered) (and_right _ _ _ (and_right _ _ _ ask))))).
 eapply ArithmeticUniformSweepWitness.open_output;[exact run|];intros L j mark flag later paid.
 rewrite ArithmeticUniformSweepWitness.output_ren.
 pose (base:=ArithmeticDevelopedPhysicalQueryMotive.base_child L A X Z P w K Y addr D depth k arg _ _ _ _ _ _ _ _ _ _ paid).
 eapply ArithmeticUniformSweepWitness.pack;[exact (and_left _ _ _ base)|exact (and_right _ _ _ base)].
Qed.

Theorem forget_prefix G e t (old:derives G (prefix M e t)):derives G (prefix A e t).
Proof.
 apply all_intro,imp_intro,imp_intro.
 match goal with |- derives (?H :: ?HB :: ?C) _ =>
  pose (move:=fun F (z:derives G F)=>under _ H _ (under _ HB _ (renaming _ _ S z)));
  pose (ctx:=H::HB::C);pose (small:=here (HB::C) H)
 end.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |- derives (?H :: ?C) _ =>
  pose (f:=fun i=>5+i); pose (more:=ArithmeticSourceModelWitnesses.under_block 5 ctx (rn S (e 0)) H);
  pose (actual:=here C H)
 end.
 pose proof (more _ (move _ old)) as before0.
 unfold prefix in before0;rewrite ArithmeticInductionSyntax.before_rename,ArithmeticRankedOccurrenceInduction.property_rename,
      ArithmeticInductionSyntax.before_rename,ArithmeticRankedOccurrenceInduction.property_rename in before0.
 eapply forget_action.
 eapply (ArithmeticRankedOccurrenceInduction.child _ (motive M));[exact before0|exact (more _ small)|exact actual].
Qed.
End Monitor.
End ArithmeticDevelopedMonitoredSweep.
Print Assumptions ArithmeticDevelopedMonitoredSweep.forget_prefix.
