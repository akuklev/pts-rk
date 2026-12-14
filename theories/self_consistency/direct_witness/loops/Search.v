(** Certificates for a finite set of forbidden conjunctions. Branching
    on a proposition constructs a proof of the fixed answer Bottom by
    applying the negative branch to the abstraction of the positive branch. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From DirectLoops Require Import Paths.
Import ListNotations.
Inductive witness := yes_top | no_bottom | variable (i:nat).
Definition facts := list (literal * witness).
Definition opposite (l:literal) : literal := (fst l,negb(snd l)).
Definition lit_equal (a b:literal) := if bit_eq(fst a)(fst b) then Bool.eqb(snd a)(snd b) else false.
Fixpoint find_fact l (xs:facts) := match xs with []=>None|(k,w)::more=>
 if lit_equal k l then Some w else find_fact l more end.
Definition support l xs := match l with (known true,true)=>Some yes_top
 |(known false,false)=>Some no_bottom|_=>find_fact l xs end.
Inductive proof := conflict (positive negative:witness) | invoke (i:nat)(args:list witness)
 | split_on (a:bit)(binder:nat)(positive negative:proof).
Fixpoint clash (xs all:facts) := match xs with
 |[]=>None|(l,w)::more=>match support (opposite l) all with
 | Some u=>Some(if snd l then conflict w u else conflict u w)|None=>clash more all end end.
Inductive status := excluded | complete (ws:list witness) | undecided (missing:list bit).
Fixpoint inspect (c:list literal)(xs:facts) := match c with
 |[]=>complete []
 |l::more=>match support (opposite l) xs with Some _=>excluded|None=>
  match inspect more xs,support l xs with
  |excluded,_=>excluded|complete ws,Some w=>complete(w::ws)
  |undecided bs,Some _=>undecided bs|complete _,None=>undecided[fst l]
  |undecided bs,None=>undecided(fst l::bs) end end end.
Inductive choice := finished (p:proof) | pending (bs:list bit) | unconstrained.
Fixpoint choose (cs:list(list literal))(xs:facts)(i:nat) := match cs with []=>unconstrained
 |c::more=>match inspect c xs with
 |complete ws=>finished(invoke i ws)|excluded=>choose more xs (S i)
 |undecided bs=>match choose more xs (S i) with
   |finished p=>finished p|unconstrained=>pending bs
   |pending ts=>pending(if Nat.leb(length bs)(length ts) then bs else ts) end end end.
Definition split_name depth := 4*depth+103.
Fixpoint search fuel (cs:list(list literal))(xs:facts) : option proof :=
 match clash xs xs with Some p=>Some p|None=>
 match choose cs xs 0 with finished p=>Some p
 |pending(a::_ )=>match fuel with
   |0=>None |S n=>let i:=split_name n in
   match search n cs (((a,true),variable i)::xs), search n cs (((a,false),variable i)::xs) with
   |Some pos,Some neg=>Some(split_on a i pos neg)|_,_=>None end end
 | _=>None end end.
Definition seed (c:list literal) : facts := map (fun p=>(snd p,variable(fst p))) (assumptions c).
Definition solve (cs:list(list literal))(target:list literal) :=
 search (length(nodup bit_eq (map fst(concat cs)))) cs (seed target).
