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
From DirectPremise Require Import History.
From DirectSymbolic Require Import Compare Original Words Address Log Success Agreement Route Counted Ports.
Definition left_tree := Machine.fork tip (num 2).
Definition right_tree := Machine.fork tip (num 1).
Definition reject_right := proj1_sig(Agreement.reject left_tree right_tree (ltac:(discriminate))).
Definition samples i := match i with
 | 0=>(Compare.term,Compare.result)
 | 1=>(top_proof,Original.guard 5 6)
 | 2=>(top_proof,Original.guard 6 5)
 | 3=>(top_proof,Original.guard 3 8)
 | 4=>(Address.read,Address.result)
 | 5=>(Log.inspect,Log.inspected_type)
 | 6=>(Success.term,Success.result)
 | 7=>(Agreement.family,Agreement.lands 7)
 | 8=>(Agreement.family,Agreement.lands 5)
 | 9=>(Route.path,Arrow Run.cell(Arrow Run.cell Run.cell))
 | 10=>(Route.provide,Route.goal)
 | 11=>(top_proof,Counted.sampled 5 6)
 | 12=>(top_proof,Counted.sampled 6 5)
 | 13=>(top_proof,Counted.sampled 3 3)
 | 14=>(Ports.consumer,Ports.result)
 | 15=>(reject_right,Arrow(Agreement.same left_tree right_tree)Bottom)
 | _=>(reject_right,Arrow(Agreement.same left_tree left_tree)Bottom) end.
Definition stream i := let '(s,t):=samples i in tokens s(tokens t []).
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction "pilot.ml" stream.
