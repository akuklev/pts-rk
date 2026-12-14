From Stdlib Require Import Lia.
From SourceInduction Require ApplicationEquality Certificate Assembler OriginalPackets.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules.
Definition rule14 k (room : 795 <= k) :
 Assembler.builder k OriginalPackets.original ArithmeticCheckerRules.rule_application_equality Certificate.shape14 :=
 ApplicationEquality.application_equality_builder k room.
Definition scheduled14 : Assembler.builder 814 OriginalPackets.original ArithmeticCheckerRules.rule_application_equality Certificate.shape14 :=
 rule14 814 ltac:(lia).
Print Assumptions rule14.
Print Assumptions scheduled14.
