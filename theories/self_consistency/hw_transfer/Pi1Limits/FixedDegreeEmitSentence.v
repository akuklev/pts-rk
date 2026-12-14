(** Universally quantified deduction and its checked Hilbert translation.
    Register zero is the numeral index. The next eight registers are the
    four prescribed width/table pairs. *)
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticTermTowerBounds.
From Hw Require Import Theories Hilbert LogicalCertificates TheoryHilbertContext CertifiedProofSearch.
From PTSHw Require Import HWDeduction HWArithmetic.
From Pi1Limits Require Export FixedDegreeEmitPacket.
Definition receivers := RoundLogic.fields
 [Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8](fun _=>Zero).
Definition price rev N := ArithmeticTermTowerBounds.iterate
 (FixedDegreeEmitPacket.height(FixedDegreeEmitSeparation.operator rev)) N.
Definition matrix rev N (b:env) :=
 let p := FixedDegreeEmitSeparation.operator rev in
 let bill := price rev N in
 Imp(Bank.models b)(Imp(Le bill(b 0))(Imp(Le bill(b 2))
 (Imp(Le bill(b 4))(Imp(Le bill(b 6))
 (FixedDegreeEmitPacket.packet p (At.parameters(numbers p)(FixedDegreeEmitUnary.degree p)N b)))))).
Definition sentence rev := ArithmeticQuantifierBlocks.alls 9 (matrix rev (Var 0) receivers).
Lemma universal rev : derives [] (sentence rev).
Proof.
 unfold sentence;do 9 apply all_intro;unfold matrix;do 5 apply imp_intro.
 apply FixedDegreeEmitPacket.separate_at_exp;[do 4 apply under;apply here|].
 intros [|[|[|[|[|[|[|j]]]]]]] hi;
 first[apply here|apply under,here|apply under,under,here|apply under,under,under,here|
 exfalso;cbn [In] in hi;lia].
Qed.
Definition hilbert rev : Checked (axiom_formula TEA) (HWArithmetic.encode(sentence rev)) :=
 HWDeduction.checked_proof _ (universal rev).
Print Assumptions universal.
Print Assumptions hilbert.
