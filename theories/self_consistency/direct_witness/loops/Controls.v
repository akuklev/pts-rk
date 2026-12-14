(** The parent invariant can fail with either child alone, even at actual
    tree valuations. Changing the update program also changes a real run. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Import Graph Machine.
From DirectAlgebra Require Import Algebra.
From DirectLoops Require Import Paths Accumulator.
Import ListNotations Core CommonCodes.
Definition satisfies t := forallb(fun c=>negb(forallb(fun pb=>
 Bool.eqb(rooted t(fst pb))(snd pb))c)) clauses.
Definition rows a :=
 let xs:=[code Id;code Machine.prev;tip;num 1;tip;a;tip] in
 map (fun p=>satisfies(fill p xs))(earlier(schema loop_succ)++[conclusion(schema loop_succ)]).
Example countermodels : rows tip=[false;true;false] /\ rows(num 1)=[true;false;false].
Proof. vm_compute;auto. Qed.
Definition changed_input := claim changed one_step(fork tip(fork tip tip)).
Definition changed_positive : {h:closed_term|Typed ε h (Algebra.at_row implications(Algebra.quote changed_input))} :=
 Algebra.evaluation implications changed one_step.
Definition changed_target :=
 let j:=Graph.goal(lit(code changed))(Graph.node(Graph.arg 0)Graph.zero) nonempty in
 close(npis(map(fun i=>(i,Algebra.C))[0;1;2]++
 [(34,NApp(NClosed(Algebra.relation implications))(raw j))])(NClosed Bottom)) eq_refl.
Print Assumptions countermodels.
Print Assumptions changed_positive.
