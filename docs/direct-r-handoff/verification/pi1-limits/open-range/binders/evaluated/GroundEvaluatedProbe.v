From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require GroundBinderLiteral GroundBinderClosed GroundProofArguments GroundDegreeShape
 GroundBinderValue GroundBinderEstimate GroundBinderEvaluated.
Import DirectRKernel.Core Structural Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Definition bound:term 1:=addition(multiplication(variable fzero)(variable fzero))(variable fzero).
Definition body:formula 2:=equal(variable fzero)(variable(fsucc fzero)).
Definition target flag:formula 1:=
 let a:=@variable 2(fsucc fzero) in let test:=less_equal(variable fzero)(addition(multiplication a a)a) in
 if flag:bool then universal(implication test body) else neg(existential(conjunction test body)).
Definition env a (_:Fin 1):=a:nat.
Definition program flag a rows:=
 app(app(GroundProofArguments.run(GroundBinderLiteral.program body flag bound)2
   (fin_match(a*a+a)(env a)))(GroundBinderValue.witness(env a)bound))
   (GroundBinderClosed.term body flag (env a)(a*a+a)rows).
Definition ceiling flag:=GroundBinderEvaluated.height body flag bound.
Theorem actual (flag:bool) a (rows:nat->Term nat 0) L
 (branches:forall i,i<=a*a+a->
  Typed ε(rows i)(translate_formula (if flag then body else neg body)
   (fin_match(@lift_closed 0(Codes.numeral i))(GroundProofArguments.digits(env a)))) /\
  GroundDegreeShape.stamp(rows i)<=ceiling flag /\ nodes(rows i)<=L):
 let t:=program flag a rows in
 let M:=Nat.max a (GroundBinderEstimate.magnitude bound a) in
 Typed ε t(translate_formula(target flag)(GroundProofArguments.digits(env a))) /\
 nodes t<=nodes(GroundBinderLiteral.program body flag bound)+
 2*(3*GroundProofArguments.coefficient*(S M)^2+2)+GroundBinderEstimate.budget bound a+2+
 GroundBinderClosed.bytes_bound body flag (env a)(a*a+a)L /\ GroundDegreeShape.stamp t<=S(ceiling flag).
Proof.
 destruct flag.
 - exact(GroundBinderEvaluated.construct body true bound (env a) a rows _
   L (Nat.le_refl _) (fun _=>Nat.le_refl a) branches).
 - exact(GroundBinderEvaluated.construct body false bound (env a) a rows _
   L (Nat.le_refl _) (fun _=>Nat.le_refl a) branches).
Qed.
Definition yes:=actual true.
Definition no:=actual false.
Print Assumptions GroundBinderValue.typed.
Print Assumptions GroundBinderEstimate.tree.
Print Assumptions GroundBinderBudget.priced.
Print Assumptions GroundBinderEvaluated.construct.
Print Assumptions yes.
Print Assumptions no.
