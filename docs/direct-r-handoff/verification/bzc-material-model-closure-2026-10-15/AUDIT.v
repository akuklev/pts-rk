(** Internal closure deductions, their exact premises, and unchanged native
    model soundness. Closed assumptions do not discharge formula premises. *)
From PTSrkModel Require Import MaterialClosure MaterialClosureInduction
  MaterialModelClosure MaterialSelectedGraphs ModelSoundness.
Module MC := MaterialClosure.MaterialClosure.
Module MI := MaterialClosureInduction.MaterialClosureInduction.
Module MM := MaterialModelClosure.MaterialModelClosure.
Module SG := MaterialSelectedGraphs.MaterialSelectedGraphs.
Set Printing Implicit.
Check MC.rule_monotone.
Check MC.least_exists.
Check MC.least_bound.
Check MC.least_minimal.
Check MC.least_closed.
Check MC.advance_exists.
Check MC.advance_bound.
Check MC.advance_least_bound.
Check MC.advance_closed.
Check MC.least_fixed_point.
Check MI.invariant_apply.
Check MI.property_from_subset.
Check MI.bounded_induction.
Check MM.certificate_equivalent.
Check MM.certificate_closed.
Check MM.certificate_fixed_point.
Check MM.certificate_induction.
Check MM.certificate_exists.
Check MM.denotation_certificate_fixed_point.
Check MM.validity_certificate_fixed_point.
Check MM.denotation_closed_relation_exists.
Check MM.validity_closed_relation_exists.
Print MC.ruleF.
Print MC.leastF.
Print MC.advanceF.
Print MI.invariantF.
Print MI.propertyF.
Check SG.bounded_formula_choice.
Check ModelSoundness.original_typing_sound.
Unset Printing Implicit.
Print Assumptions MC.rule_monotone.
Print Assumptions MC.least_exists.
Print Assumptions MC.least_bound.
Print Assumptions MC.least_minimal.
Print Assumptions MC.least_closed.
Print Assumptions MC.advance_exists.
Print Assumptions MC.advance_bound.
Print Assumptions MC.advance_least_bound.
Print Assumptions MC.advance_closed.
Print Assumptions MC.least_fixed_point.
Print Assumptions MI.invariant_apply.
Print Assumptions MI.property_from_subset.
Print Assumptions MI.bounded_induction.
Print Assumptions MM.certificate_equivalent.
Print Assumptions MM.certificate_closed.
Print Assumptions MM.certificate_fixed_point.
Print Assumptions MM.certificate_induction.
Print Assumptions MM.certificate_exists.
Print Assumptions MM.denotation_certificate_fixed_point.
Print Assumptions MM.validity_certificate_fixed_point.
Print Assumptions MM.denotation_closed_relation_exists.
Print Assumptions MM.validity_closed_relation_exists.
Print Assumptions SG.bounded_formula_choice.
Print Assumptions ModelSoundness.original_typing_sound.
