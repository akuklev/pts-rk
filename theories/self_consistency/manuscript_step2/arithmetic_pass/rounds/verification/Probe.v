From PTSrk.SelfConsistency Require Import ElementaryArithmetic.
From ManuscriptPassRounds Require RoundPath RoundChain RoundSlot RoundTransition RoundStep RoundRun RoundSource.
Definition descending_rounds : ElementaryArithmetic.derives nil RoundRun.sentence := RoundRun.universal.
Print Assumptions RoundPath.advance.
Print Assumptions RoundChain.run.
Print Assumptions RoundSlot.budgets.
Print Assumptions RoundTransition.construct.
Print Assumptions RoundStep.available.
Print Assumptions RoundStep.rule.
Print Assumptions RoundRun.construct.
Print Assumptions descending_rounds.
Print Assumptions RoundRun.round_at.
Print Assumptions RoundRun.open_edge.
Print Assumptions RoundSource.from_previous.
Print Assumptions RoundSource.all_degrees.
