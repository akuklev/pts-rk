From Stdlib Require Import Lists.List NArith.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax.
From DirectWitness Require Import Run Reading Observation.
From DirectBinder Require Import Cursor Fields.
From DirectAdmission Require Import Neutral Formation Stage Wire Ground.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Fixpoint tokens {n} (t:Term nat n) (acc:list nat) : list nat := match t with
 | 𝓤 r=>0::r::acc | var i=>1::Run.number i::acc
 | app f x=>2::tokens f (tokens x acc)
 | lam A b=>3::tokens A (tokens b acc) | Π A B=>4::tokens A (tokens B acc) end.
Definition neutral : Term nat 0 := lam (oldTy 3) (app (var fzero) (𝓤 0)).
Definition small := PEx 0 (Atom (PZero 0)).
Definition sample (i:nat) := match i with
 | 0=>(neutral, Π (oldTy 3) (𝓤 3))
 | 1=>(neutral, Π (oldTy 3) (𝓤 4))
 | 2=>(Formation.program, Cursor.reader_type)
 | 3=>(match stage (original 3) with Some t=>t | None=>𝓤 42 end,Run.cell)
 | 4=>(Fields.encode (target 3),Run.cell)
 | 5=>(Fields.encode (target 4),Run.cell)
 | 6=>(Kc small,𝓤 5)
 | 7=>(Kc small,𝓤 4)
 | _=>(Reading.K small,𝓤 5)
 end.
Definition stream i := let '(subject,T):=sample i in tokens subject (tokens T []).
Definition predicted := (N.to_nat (Wire.length true small),N.to_nat (Wire.length false small)).
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction "pilot.ml" stream predicted.
