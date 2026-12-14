From ManuscriptFixedPass Require Height FixedLayer Measures MeasureLink PassMeasures Reclaim FixedRun Allocation Endpoint.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic.
Definition fixed_pass : ElementaryArithmetic.derives nil Endpoint.sentence := Endpoint.universal.
Print Assumptions FixedLayer.return_outputs.
Print Assumptions Measures.node.
Print Assumptions Measures.fire.
Print Assumptions MeasureLink.run.
Print Assumptions PassMeasures.measured.
Print Assumptions Reclaim.code.
Print Assumptions FixedRun.run.
Print Assumptions Allocation.in_service.
Print Assumptions Endpoint.construct.
Print Assumptions fixed_pass.
Print Assumptions Height.budget.
