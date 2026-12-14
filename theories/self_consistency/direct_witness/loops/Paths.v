(** A field of a graph clause contributes one unknown root bit at each
    queried path. Constructor paths can be reduced before term emission. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Graph Machine Run.
From DirectAlgebra Require Import Algebra Midpoint.
Import Core CommonCodes Structural FiniteTables ListNotations.
Definition path := list bool.
Definition path_eq := list_eq_dec bool_dec.
Definition clause := list (path * bool).
Definition theory := list clause.
Definition paths (cs:theory) := nodup path_eq
 (flat_map Midpoint.suffixes (flat_map (map fst) cs)).
Inductive bit := known (b:bool) | field (i:nat) (rest:path).
Definition bit_eq (a b:bit) : {a=b}+{a<>b}.
Proof. decide equality;auto using bool_dec,Nat.eq_dec,path_eq. Defined.
Definition literal := (bit * bool)%type.
Fixpoint rooted t (p:path) : bool := match t with tip=>false|fork l r=>match p with
 |[]=>true|false::q=>rooted l q|true::q=>rooted r q end end.
Fixpoint peek t (p:path) := match t with
 |lit c=>known(rooted c p)|Graph.arg i=>field i p
 |node l r=>match p with []=>known true|false::q=>peek l q|true::q=>peek r q end end.
Definition at_pattern t (c:clause) := map (fun pb=>(peek t(fst pb),snd pb)) c.
(** A query is a fixed-width word of three-way selectors. The first
    selector chooses stop, left or right. At a fork the remaining word is
    passed to that child with a stop appended. This avoids traversing a
    separate table of all paths at every constructor. *)
Definition width (ps:list path) := S(fold_right Nat.max 0(map (@length bool) ps)).
Definition direction_type := @selector_type 3 0.
Definition direction i := NClosed(point 3 i).
Definition carrier ps : closed_term := fold_right Arrow (𝓤 1)(repeat direction_type(width ps)).
Definition query ps p := map (fun d=>direction(if d:bool then 2 else 1))p ++ repeat(direction 0)(width ps-length p).
Definition probe ps s p := napps s(query ps p).
Definition formals ps := map(fun i=>(i,NClosed direction_type))(seq 500(width ps)).
Definition empty ps := nlams (formals ps)(NClosed Bottom).
Definition branch ps :=
 let rest:=map NVar (seq 501 (Nat.pred(width ps)))++[direction 0] in
 nlams ([(31,NClosed(carrier ps));(32,NClosed(carrier ps))]++formals ps)
 (napps(NVar 500)[NClosed Top;napps(NVar 31)rest;napps(NVar 32)rest]).
Definition atom ps a := match a with known true=>NClosed Top|known false=>NClosed Bottom
 |field i p=>probe ps (NVar i) p end.
Definition neg a := nArrow a (NClosed Bottom).
Definition signed ps (x:literal) := if snd x then atom ps(fst x) else neg(atom ps(fst x)).
Definition identity_bottom := NLam 39 (NClosed Bottom)(NVar 39).
Definition numbered {A} start (xs:list A) := List.combine (seq start(length xs)) xs.
(** The last argument keeps every clause at exactly the same universe. *)
Definition assumptions {A} (xs:list A) := map(fun p=>(4*fst p+100,snd p))(numbered 0 xs).
Definition arguments ps c := assumptions (map(signed ps)c ++ [neg(NClosed Bottom)]).
Definition denial ps c := npis(arguments ps c)(NClosed Bottom).
Definition entries ps cs t := map(fun c=>denial ps(at_pattern t c))cs.
Definition packet ps cs t := NPi 40 (NSort 3)
 (nArrow(fold_right nArrow (NVar 40)(entries ps cs t))(NVar 40)).
Definition motive ps cs := NLam 33 (NClosed(carrier ps))(packet ps cs (Graph.arg 33)).
Definition coords ps cs := [NClosed(carrier ps);empty ps;branch ps;motive ps cs].
Definition extract_clause ps cs t hyp i :=
 let es:=entries ps cs t in
 napps hyp [nth i es (NClosed Bottom);nlams(numbered 2000 es)(NVar(2000+i))].
