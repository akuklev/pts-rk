From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From Hw Require Import Theories EAInterpretation FullNATInterpretation.
From CutTransfer Require Transfer.
From EqualityPatterns Require Import Patterns Countertuple Reflection Equivalence.
Import ListNotations.
Definition transitivity := impl (atom 0 1)(impl (atom 1 2)(atom 0 2)).
Definition wrong := impl (atom 0 1)(atom 1 2).
Example transitive_all m : Transfer.family(full_nat_translation m(sentence 3 transitivity)).
Proof. apply all_large_stages;reflexivity. Defined.
Example rejected_all m b : ~inhabited(Transfer.closed_at(Transfer.classifier(sentence 3 wrong)m b)).
Proof. intros [w];pose proof(test_from_stage 3 wrong m b eq_refl w);discriminate. Qed.
Example mixed_required : test [0;1;2] wrong=true /\ test [0;0;0] wrong=true /\ test [1;1;0] wrong=false.
Proof. repeat split;reflexivity. Qed.
Example scope_control : scope 2 transitivity->False.
Proof. discriminate. Qed.
Print Assumptions transitive_all.
Print Assumptions rejected_all.
Print Assumptions mixed_required.
