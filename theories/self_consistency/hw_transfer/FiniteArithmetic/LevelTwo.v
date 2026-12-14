From FiniteArithmetic Require GraphTable.
Example level_two : GraphTable.test 2=true.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions level_two.
