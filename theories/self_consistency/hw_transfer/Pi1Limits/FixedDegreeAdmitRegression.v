(** Two successive admissions use the first new number both as an argument
    to the next successor and as the index of the first new guard. *)
From Pi1Limits Require Import FixedDegreeAdmit.
Section Two.
Variable p:FixedDegreeAdmitStock.stock.
Variable padding:nat.
Local Abbreviation d:=(numeral(FixedDegreeAdmitSeed.degree p padding)).
Local Abbreviation z:=(FixedDegreeAdmitSeed.origin p).
Local Abbreviation one:=(FixedDegreeAdmitStep.advance p z).
Local Abbreviation two:=(FixedDegreeAdmitStep.advance p one).
Definition room:=Add(numeral(projT1(FixedDegreeAdmit.seed p padding)))
 (Add(FixedDegreeAdmitStep.cost p d z)(FixedDegreeAdmitStep.cost p d one)).
Theorem two_steps G b (M:derives G(Bank.models b))(space:widths G b room):
 derives G(And(FixedDegreeAdmitStep.joint p b d one)(FixedDegreeAdmitStep.joint p b d two)).
Proof.
 pose(fixed:=projT2(FixedDegreeAdmit.seed p padding)G b M(fun i h=>RawServices.left _ _ _ _(space i h))).
 pose(heads:=and_left _ _ _ fixed).
 pose(first:=FixedDegreeAdmitStep.write p G b d z M(fun i h=>RawServices.left _ _ _ _(RawServices.right _ _ _ _(space i h))) heads(and_right _ _ _ fixed)).
 exact(and_intro _ _ _ first(FixedDegreeAdmitStep.write p G b d one M(fun i h=>RawServices.right _ _ _ _(RawServices.right _ _ _ _(space i h))) heads first)).
Qed.
Definition second_number:two 0=TypingProgram.ap(SixCode.wire(s(FixedDegreeAdmitStock.number p)))(one 0):=eq_refl.
Definition second_admission:two 3=TypingProgram.ap(TypingProgram.ap(SixCode.wire(FixedDegreeAdmitStock.step p))(one 0))(one 3):=eq_refl.
End Two.
Print Assumptions two_steps.
