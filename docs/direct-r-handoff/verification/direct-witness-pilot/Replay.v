From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From DirectWitness Require Import Branch Retained Run Graph Machine Example Reading Hereditary Put.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel.
Import ListNotations.
Fixpoint tokens {n} (t:Term nat n) (acc:list nat) : list nat := match t with
 | 𝓤 r => 0::r::acc | var i => 1::Run.number i::acc
 | app f x => 2::tokens f (tokens x acc)
 | lam A b => 3::tokens A (tokens b acc) | Π A B => 4::tokens A (tokens B acc) end.
Definition spin := @lam nat 0 (𝓤 0) (app (var fzero) (var fzero)).
Definition sample (i:nat) := match i with
 | 0=>(Branch.spec_old,Branch.spec_type)
 | 1=>(Branch.spec_new,Branch.spec_type)
 | 2=>(Branch.one,Branch.one_type)
 | 3=>(Branch.twice,Branch.twice_type)
 | 4=>(Retained.step,Retained.step_type)
 | 5=>(Retained.twice,Retained.twice_type)
 | 6=>(Retained.fibre,Retained.fibre_type)
 | 7=>(proj1_sig (Run.evaluation Id tip), Run.proof_at (Run.quote (claim Id tip tip)))
 | 8=>(Branch.spec_new,𝓤 0)
 | 9=>(app spin spin,𝓤 0)
 | 10=>(Example.term,Example.result_type)
 | 11=>(proj1_sig (Reading.standard_attack (Atom (PZero 0)) 0 0 eq_refl),
          CommonCodes.Arrow (Reading.K (Atom (PZero 0))) CommonCodes.Bottom)
 | 12=>(Hereditary.input, Hereditary.arrow)
 | 13=>(Hereditary.identity, Hereditary.arrow)
 | _=>(Put.delivered, subst (match Put.send_type with Π _ b=>b | _=>𝓤 0 end) Example.term) end.
Definition stream i := let '(subject,T):=sample i in tokens subject (tokens T []).
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction "pilot.ml" stream.
