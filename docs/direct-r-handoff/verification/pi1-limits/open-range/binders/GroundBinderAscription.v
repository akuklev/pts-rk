From Stdlib Require Import Arith.PeanoNat Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFoundations DirectRFunctionalSyntax.
From Pi1Limits Require GroundBinderPrice GroundBinderMatrix GroundBinderShell GroundBinderClosed
 GroundProofArguments GroundDegreeShape.
Import DirectRKernel.Core Structural NegativeLogic Codes Foundations FirstOrder.
Unset Implicit Arguments.

Definition signed_at {k n} (p:formula(S k)) (flag:bool) (v:Fin k->nat) (x:Term nat n) :=
 translate_formula (if flag then p else FunctionalSyntax.neg p)
 (fin_match x (GroundProofArguments.digits v)).
Definition target {k} (p:formula(S k)) flag (v:Fin k->nat) N :=
 Π Domain (Arrow (GoodAt V0)
  (Arrow (LeAt V0(lift_closed(Codes.numeral N))) (Neg(signed_at p (negb flag) v V0)))).
Definition output {k} (p:formula(S k)) flag (v:Fin k->nat) N (row:nat->Term nat 0) :=
 lam Domain(lam(GoodAt(@V0 0))(lam(LeAt(shift(@V0 0))(lift_closed(Codes.numeral N)))
  (GroundBinderShell.build p flag (shift(shift(@V0 0))) (shift(@V0 1)) (@V0 2)
   (GroundProofArguments.digits v)(fun j=>@lift_closed 3(admitted_numeral(v j))) N(fun i=>@lift_closed 3(row i))))).
Theorem checked {k} (p:formula(S k))(flag:bool)(v:Fin k->nat) N row c L
 (fixed:GroundBinderClosed.branches p flag<=c)
 (rows:forall i,i<=N ->
  Typed ε(row i)(signed_at p flag v(@lift_closed 0(Codes.numeral i))) /\
  GroundDegreeShape.stamp(row i)<=c /\ nodes(row i)<=L):
 let t:=output p flag v N row in
 Typed ε t(target p flag v N) /\ nodes t<=GroundBinderClosed.bytes_bound p flag v N L /\
 GroundDegreeShape.stamp t<=S c.
Proof. exact(GroundBinderClosed.construct p flag v N row c L fixed rows). Qed.
Definition all_positive {k} (p:formula(S k)):=checked p true.
Definition all_negative {k} (p:formula(S k)):=checked p false.
Print Assumptions GroundBinderPrice.substitution.
Print Assumptions GroundBinderPrice.annotation.
Print Assumptions GroundBinderMatrix.conflicting_rows.
Print Assumptions GroundBinderShell.typed.
Print Assumptions GroundBinderClosed.construct.
Print Assumptions all_positive.
Print Assumptions all_negative.
