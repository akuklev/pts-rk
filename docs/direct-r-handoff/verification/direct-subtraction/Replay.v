From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine Graph.
From DirectBinary Require Import Language.
From DirectAlgebra Require Import Algebra.
From DirectWitness Require Import Observation.

Import CommonCodes Core Structural FiniteTables ListNotations.
Fixpoint tokens {n} (t:Term nat n)(acc:list nat) : list nat := match t with
 | 𝓤 i=>0::i::acc | var v=>1::Run.number v::acc
 | Π a b=>4::tokens a(tokens b acc) | lam a b=>3::tokens a(tokens b acc)
 | app a b=>2::tokens a(tokens b acc) end.
From DirectSymbolic Require Import Agreement.
From DirectSubtraction Require Import Step Folds Lockstep Ground Threshold Specialize Refute Macro Joined Fusion.
Definition refute_case k n y := Refute.program (Agreement.bit y)(num k)(num n)y.
Definition target k n y := Arrow(Specialize.claim(num k)(num n)y)Bottom.
Definition refute_pair k n y := (refute_case k n y,target k n y).
Definition actual := proj1_sig(Ground.original(num 3)(num 5)).
Definition example := Machine.fork (num 2)(num 3).
Definition macro := proj1_sig(Macro.provide Head Tail example).
Definition macro_type := Macro.result(Algebra.quote(code Tail))(Algebra.quote(code Head))
 (Algebra.quote example)(Algebra.quote(run(minus Head Tail)example)).
Definition odd_fuel := Machine.fork (num 5)tip.
Definition odd_env := Machine.fork (num 2)(Machine.fork (num 1)tip).
Definition samples i := match i with
 |0=>(Step.reject false,Step.target false)
 |1=>(Step.reject true,Step.target true)
 |2=>(Folds.family,Agreement.lands 4)
 |3=>(Folds.family,Agreement.lands 5)
 |4=>(Folds.to_addresses,Folds.addresses_type)
 |5=>(Threshold.read true,Threshold.signature true)
 |6=>(Threshold.read false,Threshold.signature false)
 |7=>refute_pair 4 4 (num 3)
 |8=>refute_pair 4 7 tip
 |9=>refute_pair 6 2 (num 1)
 |10=>refute_pair 4 4 tip
 |11=>refute_pair 4 7 (num 3)
 |12=>(actual,Specialize.claim(num 3)(num 5)(num 2))
 |13=>(actual,Specialize.claim(num 3)(num 5)(num 1))
 |14=>(Macro.formula,close(npis Macro.indices(NSort 7))eq_refl)
 |15=>(Macro.formula,close(npis Macro.indices(NSort 9))eq_refl)
 |16=>(macro,macro_type)
 |17=>(Joined.reject false,Joined.result false)
 |18=>(Joined.reject true,Joined.result true)
 |19=>(proj1_sig(Fusion.provide example),Fusion.cert(Algebra.quote example))
 |20=>(proj1_sig(Ground.original tip odd_env),Specialize.claim tip odd_env odd_env)
 |_ =>(Refute.program false odd_fuel odd_env tip,Arrow(Specialize.claim odd_fuel odd_env tip)Bottom) end.
Definition stream i := let '(s,t):=samples i in tokens s(tokens t []).
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction "pilot.ml" stream.
