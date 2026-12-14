(** Positive graph elimination for one strip, with arbitrary discarded
    subtrees, in both directions of the output constructor test. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Graph Machine Run Retained.
From DirectAlgebra Require Import Algebra.
From DirectLoops Require Import Paths Search Emit Accumulator.
From DirectSymbolic Require Import Demand.
From DirectSubtraction Require Import Window.
Import Core CommonCodes Structural FiniteTables ListNotations.
Definition cs := Window.clauses 1 0.
Definition ps := paths cs.
Definition method r := close(Emit.law ps cs r)(ltac:(destruct r;vm_compute;reflexivity)).
Definition result r := close(Emit.law_type ps cs r)(ltac:(destruct r;vm_compute;reflexivity)).
Lemma methods r : Typed ε (method r)(result r).
Proof. destruct r;Retained.check_term. Qed.
Definition fork_or_empty (more:bool) i :=
 if more then Graph.node (Graph.arg i)(Graph.arg(S i)) else Graph.zero.
Definition specimen more :=
 Graph.goal (lit(code strip)) (Graph.node (Graph.node(Graph.arg 0)Graph.zero)
 (Graph.node(Graph.arg 1)(fork_or_empty more 2))) (fork_or_empty(negb more) 4).
Definition slot more := 2 * length(need_paths 1 0) + (if more:bool then 0 else 1).
Definition vars := seq 0 6.
Definition finish more :=
 let j:=specimen more in let i:=slot more in
 close(nlams(map(fun k=>(k,NClosed(carrier ps)))vars++[(34,packet ps cs j)])
   (napps(extract_clause ps cs j (NVar 34) i)
      (map Accumulator.want(at_pattern j(nth i cs []))++[identity_bottom])))
 (ltac:(destruct more;vm_compute;reflexivity)).
Definition parameters more := map(fun i=>(i,Algebra.C))vars++
 [(34,NApp(NClosed(Algebra.relation implications))(Accumulator.raw(specimen more)))].
Definition reject more := close(nlams(parameters more)
 (napps (NClosed(finish more))
 (map(fun i=>napps(NVar i)(firstn 3(coords ps cs)))vars++
 [napps(NVar 34)(coords ps cs++map(fun r=>NClosed(method r))ops)])))
 (ltac:(destruct more;vm_compute;reflexivity)).
Definition target more := close(npis(parameters more)(NClosed Bottom))
 (ltac:(destruct more;reflexivity)).
Theorem rejects_change more : Typed ε (reject more)(target more).
Proof. destruct more;Retained.check_term. Qed.
Print Assumptions methods.
Print Assumptions rejects_change.
