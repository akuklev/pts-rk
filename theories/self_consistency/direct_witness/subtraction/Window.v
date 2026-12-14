(** Horn clauses for the actual subtraction loop. At a successor the first
    child is queried one place deeper than the parent; the second child
    transports that observation through Tail. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From DirectWitness Require Import Graph Machine.
From DirectAlgebra Require Import Midpoint.
From DirectLoops Require Import Paths Search Emit Accumulator.
From DirectSymbolic Require Import Demand.
Import ListNotations.
Definition rightward := repeat true.
Fixpoint auxiliary p (path:list bool) : list(Machine.program*list bool) := (p,path)::
 match p with
 |Then g h=>auxiliary g(match h with Tail=>true::path|Head=>false::path|_=>path end)++auxiliary h path
 |_=>[] end.
Definition origin p (path:list bool) :=
 match p with
 |Id=>path |Tail=>true::path |Head=>false::path
 |Then Tail Head=>true::false::path
 |Then (Then Tail Head) Tail=>true::false::true::path
 |_=>path end.
Definition eq_paths ps a b : theory := [ps++[(a,true);(b,false)];ps++[(a,false);(b,true)]].
Definition project (pp:Machine.program*list bool) := let '(p,path):=pp in
 eq_paths(Accumulator.shape p [false])(Midpoint.input++origin p path)(Midpoint.output++path).
Definition guard fuel := let input:=Midpoint.input++[false] in
 (input++rightward fuel,false)::match fuel with
 |0=>[]|S n=>[(input++rightward n,true)] end.
Definition stripping fuel depth :=
 eq_paths(Accumulator.shape strip [false]++guard fuel)
 (Midpoint.input++true::rightward(fuel+depth)) (Midpoint.output++rightward depth).
Definition need_paths n d :=
 auxiliary Id (rightward(n+d)) ++ flat_map (fun i=>auxiliary (Then Machine.prev Tail)(rightward(d+i)))(seq 0 n).
Definition clauses n d :=
 flat_map project (need_paths n d) ++
 flat_map(fun i=>stripping (n-i)(d+i))(seq 0 (S n)).
Example one : complete(clauses 1 0)=true.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions one.
