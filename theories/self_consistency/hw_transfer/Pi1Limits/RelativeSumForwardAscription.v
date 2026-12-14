(** The calibrated compiler at the original 2S guard and at H margin zero. *)
From Stdlib Require Import NArith.NArith.
From Hw Require Import Theories Syntax Hilbert ProofCode EAInterpretation FullNATInterpretation HSetoidSemantics.
From Pi1Limits Require RelativeDomain RelativeMatrix RelativeRecovery RelativeSumLocal RelativeSumShallow
 RelativeSumMargin RelativeCardReadSingle ZeroMarginLaws SumArithmeticSeed RelativeSumForward DirectNumbers.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition shallow B M hm fixed p (bp:bounded p) n k w v (wf:formula_wf TPred p=true)
 (sc:scoped k p=true)
 (represented:forall i,RelativeDomain.margin B M 0(w i) /\ RelativeDomain.margin B M n(v(2*i)) /\
   RelativeDomain.margin B M n(v(S(2*i))) /\ RelativeSumMargin.addition B M(v(2*i))(v(S(2*i)))(w i)):
 RelativeRecovery.interpret B M w(RelativeMatrix.matrix p) <->
 RelativeRecovery.interpret B M v(RelativeMatrix.matrix(SumInterpretation.sum_matrix p)):=
 RelativeSumShallow.correspondence B M hm fixed p bp n k w v wf sc represented.

Definition at_zero (scalar:RelativeCardReadSingle.uniform_graphs)
 (ea:forall op,Provable TEA(SumArithmeticSeed.formula_at op))
 (rec:forall c,Provable TH(ZeroMarginLaws.sentence c))
 (sum:RelativeSumLocal.certificate) phi
 (legal:pi1_pred_sentenceb phi=true)(source:Provable TEA(ea_double_superexp_translation phi)):
 Provable TH(full_nat_translation 0 phi):=
 RelativeSumForward.forward scalar ea rec sum phi legal source.
Definition arithmetized (fixed:RelativeSumForward.inputs):forall (i p:N),
 exists n out, DirectNumbers.test true i p n out=true:=RelativeSumForward.numerical fixed.
Print Assumptions shallow.
