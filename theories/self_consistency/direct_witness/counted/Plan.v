(** Replace precisely the counted instruction by a tagged unary node.
    Expansion recovers the source program as syntax, under every loop. *)
From Stdlib Require Import Lists.List Bool.Bool.
From DirectWitness Require Import Machine Graph.
From DirectBinary Require Import Evaluate.
Inductive atom := id | nil | head | tail.
Inductive binary_op := pair | seq | iter.
Inductive plan := basic(a:atom) | binary(k:binary_op)(l r:plan) | counted(t:plan).
Definition leaf a := match a with id=>Id|nil=>Nil|head=>Head|tail=>Tail end.
Definition branch k := match k with pair=>Both|seq=>Then|iter=>Loop end.
Fixpoint expand s := match s with basic a=>leaf a|binary k l r=>branch k(expand l)(expand r)
 |counted t=>Evaluate.counted(expand t) end.
Definition same (a b:program) : {a=b}+{a<>b}. Proof. decide equality. Defined.
Fixpoint compile p : plan := match p with
 |Id=>basic id|Nil=>basic nil|Head=>basic head|Tail=>basic tail
 |Both a b=>binary pair(compile a)(compile b)
 |Loop a b=>binary iter(compile a)(compile b)
 |Then a b=>match a with
    |Both t Head=>if same b (Both Head(le Head Tail)) then counted(compile t)
                  else binary seq(compile a)(compile b)
    |_=>binary seq(compile a)(compile b) end
 end.
Theorem roundtrip p : expand(compile p)=p.
Proof.
 induction p as [ | | | |a IHa b IHb|a IHa b IHb|a IHa b IHb];try reflexivity;
 try solve[cbn;congruence].
 cbn [compile]. destruct a; try solve[cbn [expand branch];rewrite IHa,IHb;reflexivity].
 destruct a2;try solve[cbn [expand branch];rewrite IHa,IHb;reflexivity].
 destruct(same b (Both Head(le Head Tail))) as [->|N];[|cbn [expand branch];congruence].
 change (Both (expand(compile a1)) Head=Both a1 Head) in IHa.
 injection IHa as H. cbn [expand]; now rewrite H.
Qed.
Theorem marked t : compile(Evaluate.counted t)=counted(compile t).
Proof. cbn [Evaluate.counted compile];destruct(same _ _);congruence. Qed.
Fixpoint code s := match s with
 |basic a=>Graph.code(leaf a)
 |binary k l r=>instruction(match k with pair=>4|seq=>5|iter=>6 end)(fork(code l)(code r))
 |counted t=>instruction 7(code t) end.
Print Assumptions roundtrip.
Print Assumptions marked.
