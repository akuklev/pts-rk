From Stdlib Require Import Lists.List NArith.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax.
From DirectWitness Require Import Run Reading Observation.
From DirectBinder Require Import Cursor Fields.
From DirectAdmission Require Import Neutral Formation Stage.
From DirectBinary Require Import Language Formula Evaluate Dictionary Unpack Literal Classifier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Fixpoint wire_tokens {n} (t:Term nat n) (acc:list nat) : list nat := match t with
 | 𝓤 r=>0::r::acc | var i=>1::Run.number i::acc
 | app f x=>2::wire_tokens f (wire_tokens x acc)
 | lam A b=>3::wire_tokens A (wire_tokens b acc) | Π A B=>4::wire_tokens A (wire_tokens B acc) end.
From Stdlib Require Import Lists.List.
From DirectWitness Require Import Machine.
From DirectBinary Require Import Standard Parse Control Reuse Second Boundary.
Definition sample (i:nat) := match i with
 | 0=>(Standard.classifier Op.BottomQuery,𝓤 7) | 1=>(Standard.classifier Op.BottomQuery,𝓤 6)
 | 2=>(Standard.classifier Op.ProofQuery,𝓤 7) | 3=>(Reuse.build,Cursor.reader_type)
 | 4=>(Reuse.staged 3,Run.cell) | 5=>(Fields.encode(Second.result 3),Run.cell)
 | 6=>(Fields.encode(Second.result 4),Run.cell)
 | 7=>(lam (Neutral.oldTy 3)(Syntax.app Second.poly (Neutral.exposed 3)),Π (Neutral.oldTy 3)(Second.classifier 3))
 | 8=>(lam (Neutral.oldTy 3)(Syntax.app Second.poly (Neutral.exposed 3)),Π (Neutral.oldTy 3)(Second.classifier 4))
 | _=>(@Literal.term 0 (Dictionary.number 37),Run.cell) end.
Definition stream i := let '(subject,T):=sample i in wire_tokens subject (wire_tokens T []).
Definition stats op :=
 let t:=Standard.image op in let s:=packed t in (List.length s,equal(decode s)t).
Definition source_bits := Parse.BC.binary (Second.source 3).
Definition specimen (_:unit) :=
 let s:=Second.source 3 in let t:=Second.result 3 in
 let parsed:=run Parse.parser (Parse.bits(true::rev source_bits)) in
 (Second.Ck.check s,Second.Ck.check t,equal parsed (Cursor.raw s)).
Definition sizes := (Boundary.bits (Second.Ck.quote_typing Observation.identity),List.length source_bits).
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction "pilot.ml" stream stats specimen sizes.
