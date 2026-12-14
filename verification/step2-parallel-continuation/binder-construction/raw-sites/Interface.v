(** Integration check against the source scheduler's compiled original rule. *)
From BinderConstruction Require ProductSite Recover Sites RuleInference LambdaSite.
From SourceInduction Require BinderSite ProductRule Assembler OriginalPackets.
Definition collector : ProductRule.collector ProductSite.levels := BinderSite.collect_sites.
Definition product_rule k (room:795<=k) : Assembler.builder k OriginalPackets.original _ ProductRule.shape12 :=
 BinderSite.original_product_equality k room.
Set Printing Width 120.
Check Recover.construct.
Check Sites.construct.
Check RuleInference.closed.
Check ProductSite.collect.
Check LambdaSite.from_packets.
Check collector.
Check product_rule.
Print Assumptions collector.
Print Assumptions product_rule.
