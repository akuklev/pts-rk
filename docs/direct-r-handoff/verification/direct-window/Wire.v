From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run.
From DirectWindow Require Import Window Fold Prefix Course Example Query Frontier Ports GroundTerms.
Require DirectWindowSource.Export.
Import CommonCodes Core Structural FiniteTables ListNotations.
Fixpoint tokens {n} (t:Term nat n)(acc:list nat) : list nat := match t with
 | 𝓤 i=>0::i::acc | var v=>1::Run.number v::acc
 | Π a b=>4::tokens a(tokens b acc) | lam a b=>3::tokens a(tokens b acc)
 | app a b=>2::tokens a(tokens b acc) end.

Definition case_at (f:nat->bool) r i h :=
 DirectWindow.Fold.run (good f (S r))(f i)(proj1_sig(Prefix.select f r i h)).
Definition sample_bits := [false;true;false;true].
Definition sample_rows : list wire := [([2],0);([],1);([2],2);([],3)].
Lemma permitted : forall w, In w sample_rows -> yes sample_bits w.
Proof. intros w [<-|[<-|[<-|[<-|[]]]]];intro premises;try reflexivity;
 apply(premises 2);now left. Qed.
Definition open_use := Query.specialize_bits proof_query sample_bits sample_rows true false
 ltac:(change(0<4);lia) permitted (fun _=>eq_refl).
Definition samples i : closed_term * closed_term := match i with
 |0=>(DirectWindow.Fold.program,DirectWindow.Fold.classifier)
 |1=>(DirectWindow.Fold.program,𝓤 1)
 |2=>(case_at(fun _=>true) 2 2 (Nat.le_refl _),Arrow Top Top)
 |3=>(case_at(fun _=>true) 2 2 (Nat.le_refl _),Arrow Top Bottom)
 |4=>(case_at(fun i=>Nat.eqb i 1) 3 1 (ltac:(repeat constructor)),Arrow Bottom Top)
 |5=>(case_at(fun i=>Nat.eqb i 1) 3 1 (ltac:(repeat constructor)),Arrow Top Top)
 |6=>(proj1_sig Example.pair,Example.target) |7=>(proj1_sig Example.pair,Bottom)
 |8=>(proj1_sig Example.negative,Arrow Example.open_K Bottom)
 |9=>(proj1_sig Example.negative,Arrow Example.open_K Top)
 |10=>(DirectWindowSource.Export.t,DirectWindowSource.Export.K)
 |11=>(DirectWindowSource.Export.t,Query.K proof_query true)
 |12=>(DirectWindowSource.Export.K,𝓤 3)
 |13=>(DirectWindowSource.Export.K,𝓤 2)
 |14=>(proj1_sig open_use,Arrow(Query.K proof_query false)(Arrow Top Bottom))
 |15=>(proj1_sig open_use,Arrow(Query.K proof_query true)(Arrow Top Bottom))
 |16=>(Query.t proof_query,Query.K proof_query true)
 |_ =>(Query.t proof_query,Query.K proof_query false) end.
Definition stream i := let '(s,t):=samples i in tokens s(tokens t []).
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction "pilot.ml" stream.
