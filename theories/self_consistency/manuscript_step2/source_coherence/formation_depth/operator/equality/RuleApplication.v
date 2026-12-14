(** Source regularity for an original application in the joint induction.
    Its typing component reads the original operator and operand in order. *)
From ManuscriptFormationEquality Require Joint.
From ManuscriptTraceRegularity Require RuleSix.
From ManuscriptFormationGraph Require RuleGraph.
From SourceInduction Require Assembler.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticBoundedQuantifierBlocks.

Import StructuralCodes ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Theorem builder :
  Assembler.builder 2442 Joint.joint
    (RuleGraph.cl RuleGraph.application) (RuleGraph.shape RuleGraph.application).
Proof.
  intros G V R c cs f lo out physical credit.
  rewrite Joint.components. apply and_intro.
  - exact (RuleSix.builder Joint.extra G V R c cs f lo out physical credit).
  - apply ArithmeticBoundedQuantifierBlocks.introduce, imp_intro, false_elim.
    eapply (ArithmeticTreeDeductions.unary_distinct _ CVar ERefl).
    + discriminate.
    + apply here.
Qed.
Print Assumptions builder.
