From ManuscriptPassRounds Require RoundRun RoundSource RoundReadback.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic.
Definition same_tape : ElementaryArithmetic.derives nil RoundRun.sentence := RoundRun.universal.
Goal True. idtac "BEGIN at_round". Abort.
Print Assumptions RoundReadback.at_round.
Goal True. idtac "END at_round". Abort.
Goal True. idtac "BEGIN shared_field". Abort.
Print Assumptions RoundReadback.shared_field.
Goal True. idtac "END shared_field". Abort.
Goal True. idtac "BEGIN descending". Abort.
Print Assumptions RoundReadback.descending.
Goal True. idtac "END descending". Abort.
Goal True. idtac "BEGIN final_degree". Abort.
Print Assumptions RoundReadback.final_degree.
Goal True. idtac "END final_degree". Abort.
