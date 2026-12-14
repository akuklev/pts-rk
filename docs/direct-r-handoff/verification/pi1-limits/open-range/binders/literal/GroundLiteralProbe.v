From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRProofs DirectRFunctionalSyntax.
From Pi1Limits Require GroundBinderLiteral GroundBinderClosed GroundProofArguments GroundDegreeShape.
Import DirectRKernel.Core Structural NegativeLogic Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Definition bound:term 1:=addition(variable fzero)(successor zero).
Definition body:formula 2:=equal(variable fzero)(variable(fsucc fzero)).
Definition target flag:formula 1:=
 let test:=less_equal(variable fzero)(addition(variable(fsucc fzero))(successor zero)) in
 if flag:bool then universal(implication test body) else neg(existential(conjunction test body)).
Definition env a (_:Fin 1):=a:nat.
Definition program flag a rows:=
 app(app(GroundProofArguments.run(GroundBinderLiteral.program body flag bound)2
   (fin_match(a+1)(env a)))(Kernel.ground_add_proof a 1))
   (GroundBinderClosed.term body flag (env a)(a+1)rows).
Theorem actual flag a rows c L
 (fixed:GroundBinderLiteral.operator_bound body flag bound<=c)
 (fee:GroundDegreeShape.stamp(Kernel.ground_add_proof a 1)<=c)
 (branches:forall i,i<=a+1->
  Typed ε(rows i)(translate_formula (if flag then body else neg body)
   (fin_match(@lift_closed 0(Codes.numeral i))(GroundProofArguments.digits(env a)))) /\
  GroundDegreeShape.stamp(rows i)<=c /\ nodes(rows i)<=L):
 let t:=program flag a rows in
 Typed ε t(translate_formula(target flag)(GroundProofArguments.digits(env a))) /\
 nodes t<=nodes(GroundBinderLiteral.program body flag bound)+
 2*(3*GroundProofArguments.coefficient*(S(a+1))^2+2)+nodes(Kernel.ground_add_proof a 1)+2+
 GroundBinderClosed.bytes_bound body flag (env a)(a+1)L /\ GroundDegreeShape.stamp t<=S c.
Proof.
 assert(ev:Typed ε(Kernel.ground_add_proof a 1)
  (EqAt(translate_term(GroundProofArguments.digits(env a))bound)(lift_closed(Codes.numeral(a+1))))).
 { unfold bound,GroundProofArguments.digits,env. cbn [translate_term]. rewrite !lift_closed_zero.
   apply Kernel.ground_add_typed. }
 destruct flag;exact(GroundBinderLiteral.construct body _ bound (env a)(a+1)rows
  (Kernel.ground_add_proof a 1)c(a+1)L fixed (Nat.le_refl _) (fun _=>ltac:(unfold env;lia)) ev fee branches).
Qed.
Definition yes:=actual true.
Definition no:=actual false.
Print Assumptions GroundBinderLiteral.bridge.
Print Assumptions GroundBinderLiteral.decode.
Print Assumptions GroundBinderLiteral.construct.
Print Assumptions yes.
Print Assumptions no.
