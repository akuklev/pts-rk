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
From DirectCounted Require Import Gate Plan Trace Execute Checker Transport Diagonal Control Observe.
From DirectBinary Require Import Evaluate.
From DirectAlgebra Require Import Algebra.
From DirectWitness Require Import Branch.
Definition code_count := Evaluate.counted Machine.Tail.
Definition claim_count x bit :=
 Trace.at_(Run.quote(Execute.row (Plan.compile code_count)x(Machine.fork(Machine.right x)(num(encode_bool bit))))).
Definition sample x bit := (proj1_sig(Execute.compiled code_count x),claim_count x bit).
Definition env b v := Machine.fork (num b)(num v).
Definition uneven := Machine.fork (Machine.fork (num 3)tip)(Machine.fork (num 5)tip).
Definition refuter := Transport.refute tip (num 1) (ltac:(discriminate)).
Definition changed_scope right := Arrow
 (Transport.comparison(Algebra.quote(Transport.codes_changed 1))(Algebra.quote right))Bottom.
Definition samples i : closed_term * closed_term := match i with
 |0=>(Checker.classifier Op.BottomQuery,𝓤 9)
 |1=>(Checker.classifier Op.BottomQuery,𝓤 8)
 |2=>sample(env 2 2)true |3=>sample(env 2 2)false
 |4=>sample(env 2 3)false |5=>sample(env 2 3)true
 |6=>sample(env 2 1)true |7=>sample tip true |8=>sample uneven true
 |9=>(Gate.term,Gate.signature)
 |10=>(Diagonal.program,close(npis Diagonal.world Diagonal.fixrow)eq_refl)
 |11=>(Diagonal.reject,close(npis(Diagonal.world++[(62,Diagonal.excludes)])(NClosed Bottom))eq_refl)
 |12=>(Control.term 3 2,𝓤 0) |13=>(Control.term 3 2,𝓤 1)
 |14=>(Observe.both,Observe.result) |15=>(Observe.worker,Observe.signature)
 |16=>(proj1_sig refuter,Arrow(Transport.comparison(Algebra.quote tip)(Algebra.quote(num 1)))Bottom)
 |17=>(proj1_sig(Transport.reject 0),changed_scope (Transport.codes_new 1))
 |_ =>(proj1_sig(Transport.reject 0),changed_scope (Transport.codes_changed 1)) end.
Definition stream i := let '(s,t):=samples i in tokens s(tokens t []).
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction "pilot.ml" stream.
