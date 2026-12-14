From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine Graph.
From DirectBinary Require Import Language.
From DirectAlgebra Require Import Algebra.
From DirectWitness Require Import Observation.
From DirectLoops Require Import Bound Accumulator Controls Target Slice.
Import CommonCodes Core Structural FiniteTables ListNotations.
Fixpoint tokens {n} (t:Term nat n)(acc:list nat) : list nat := match t with
 | 𝓤 i=>0::i::acc | var v=>1::Run.number v::acc
 | Π a b=>4::tokens a(tokens b acc) | lam a b=>3::tokens a(tokens b acc)
 | app a b=>2::tokens a(tokens b acc) end.
Definition samples i := match i with
 | 0=>(Target.classifier Op.BottomQuery,𝓤 9)
 | 1=>(Target.classifier Op.BottomQuery,𝓤 7)
 | 2=>(Accumulator.reject false,Accumulator.target false)
 | 3=>(Accumulator.reject true,Accumulator.target true)
 | 4=>(Accumulator.reject false,Controls.changed_target)
 | 5=>(proj1_sig Controls.changed_positive,Algebra.at_row implications(Algebra.quote Controls.changed_input))
 | 6=>(Slice.reader Op.ProofQuery 0,Slice.result)
 | _=>(top_proof,Slice.value Op.ProofQuery 0 1) end.
Definition stream i := let '(s,t):=samples i in tokens s(tokens t []).
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction "pilot.ml" stream.
