From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel.
From DirectWitness Require Import Run Machine.
From DirectBinder Require Import Cursor.
From DirectBinary Require Import Dictionary Parse Language Second.
From DirectWord Require Import Normalize Alias Presence Fixed Trace.
Import ListNotations CommonCodes Core.
Local Open Scope bool_scope.

Fixpoint wire_tokens {n} (t:Term nat n) (acc:list nat) : list nat := match t with
 | 𝓤 r=>0::r::acc | var i=>1::Run.number i::acc
 | app f x=>2::wire_tokens f (wire_tokens x acc)
 | lam A b=>3::wire_tokens A (wire_tokens b acc) | Π A b=>4::wire_tokens A (wire_tokens b acc) end.
Definition samples (i:nat) := match i with
 | 0=>(Fixed.classifier Op.BottomQuery,𝓤 7) | 1=>(Fixed.classifier Op.BottomQuery,𝓤 6)
 | 2=>(Fixed.classifier Op.ProofQuery,𝓤 7)
 | 3=>(Presence.unit_term,Presence.present Run.empty)
 | 4=>(Presence.unit_term,Presence.present (Run.combine Run.empty Run.empty))
 | 5=>(Presence.test_fork, close (npis [(0,Run.C);(1,Run.C)]
      (Presence.presence (Run.nodeN (NVar 0)(NVar 1)))) eq_refl)
 | 6=>(Trace.read,Trace.read_type) | 7=>(Trace.generation,Trace.returns 6)
 | _=>(Trace.generation,Trace.returns 1) end.
Definition stream i := let '(s,t):=samples i in wire_tokens s (wire_tokens t []).
Definition probe t := let p:=Normalize.value t in
 equal (run normalize t)(Dictionary.number p) &&
 equal (run read_number t)(num p) &&
 equal (run read_source t)(run Parse.parser(Dictionary.number p)).
Definition alias_check n := equal (run Unpack.integer (singleton n))(num n) &&
 equal (run Parse.parser (singleton n)) tip &&
 equal (run read_number (singleton n))(num 1).
Definition specimen (_:unit) := let c:=Second.source 3 in
 let word:=bits(true::rev (Parse.BC.binary c)) in
 (length (Parse.BC.binary c),equal (run read_source word) (Cursor.raw c)).
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction "pilot.ml" stream probe alias_check specimen.
