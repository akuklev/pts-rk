From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine Graph.
From DirectBinary Require Import Language.
From DirectPremise Require Import Composition History Visit Hybrid Separator Automaton Small.
Import CommonCodes Core Structural FiniteTables ListNotations.
Fixpoint tokens {n} (t:Term nat n)(acc:list nat) : list nat := match t with
 | 𝓤 i=>0::i::acc | var v=>1::Run.number v::acc
 | Π a b=>4::tokens a(tokens b acc) | lam a b=>3::tokens a(tokens b acc)
 | app a b=>2::tokens a(tokens b acc) end.
Definition samples i := match i with
 | 0=>(Hybrid.classifier Op.BottomQuery,𝓤 9)
 | 1=>(Hybrid.classifier Op.BottomQuery,𝓤 7)
 | 2=>(Hybrid.classifier Op.ProofQuery,𝓤 9)
 | 3=>(Composition.reuse,Composition.reuse_type)
 | 4=>(History.forget,History.forget_type)
 | 5=>(Visit.walk,Visit.walk_type)
 | 6=>(Automaton.worker,Automaton.worker_type)
 | 7=>(top_proof,Small.tested (claim Nil tip tip))
 | 8=>(top_proof,Small.tested Small.bad)
 | 9=>(Small.guarded,Arrow Run.cell(𝓤 7))
 | _=>(Small.guarded,Arrow Run.cell(𝓤 1)) end.
Definition stream i := let '(s,t):=samples i in tokens s(tokens t []).
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction "pilot.ml" stream.
