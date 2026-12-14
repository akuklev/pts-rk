(** Check the consumer's literal shape and original packet template. *)
From BinderLambda Require LambdaPacket.
From SourceInduction Require Certificate Assembler OriginalPackets.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules.
Definition original_rule_13 k (room:814 <= k) :
 Assembler.builder k OriginalPackets.original ArithmeticCheckerRules.rule_lambda_equality Certificate.shape13 :=
 LambdaPacket.original_lambda_equality k room.
Check original_rule_13.
Print Assumptions original_rule_13.
