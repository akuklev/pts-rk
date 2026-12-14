From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine Graph.
From DirectBinary Require Import Language.
From DirectAlgebra Require Import Algebra Nil Midpoint Comparison Raise Published.
Import CommonCodes Core Structural FiniteTables ListNotations.
Fixpoint tokens {n} (t:Term nat n)(acc:list nat) : list nat := match t with
 | 𝓤 i=>0::i::acc | var v=>1::Run.number v::acc
 | Π a b=>4::tokens a(tokens b acc) | lam a b=>3::tokens a(tokens b acc)
 | app a b=>2::tokens a(tokens b acc) end.
Definition samples i := match i with
 | 0=>(Nil.refuter,Nil.target)
 | 1=>(Nil.at_empty,Arrow Nil.wrong Bottom)
 | 2=>(Nil.at_empty,Arrow (Algebra.row(Algebra.quote(claim Machine.Nil tip tip)))Bottom)
 | 3=>(Midpoint.refuter,Midpoint.target)
 | 4=>(Midpoint.refuter,Nil.target)
 | 5=>(Comparison.reader implications,Comparison.reader_type implications)
 | 6=>(Raise.term,Raise.result)
 | 7=>(proj1_sig(Algebra.evaluation shallow Machine.Nil tip),Algebra.row(Algebra.quote(claim Machine.Nil tip tip)))
 | 8=>(proj1_sig(Algebra.evaluation implications Midpoint.example tip),
        Algebra.at_row implications(Algebra.quote(claim Midpoint.example tip tip)))
 | _=>(Nil.at_empty,Arrow Published.old_bad Bottom) end.
Definition stream i := let '(s,t):=samples i in tokens s(tokens t []).
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction "pilot.ml" stream.
