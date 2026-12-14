(** Loop Id prev starts at its environment and returns the preceding
    accumulator at each step. Test both directions of the root-constructor
    observation using the recursive row and the update row at one rank. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Graph Machine Run Retained.
From DirectAlgebra Require Import Algebra Midpoint.
From DirectLoops Require Import Paths Search Emit.
Import Core CommonCodes Structural FiniteTables ListNotations.
Definition tag p i : clause := match i with 0=>[(Midpoint.tag p 0,false)]
 |S n=>[(Midpoint.tag p n,true);(Midpoint.tag p i,false)] end.
Fixpoint shape p here : clause :=
 let number:=match p with Id=>0|Machine.Nil=>1|Head=>2|Tail=>3|Both _ _=>4|Then _ _=>5|Loop _ _=>6 end in
 tag here number ++ match p with Both f g|Then f g|Loop f g=>
 shape f(here++[true;false])++shape g(here++[true;true])|_=>[] end.
Definition same_bit p from to : theory :=
 let tags:=shape p [false] in
 [tags++[(Midpoint.input++from,true);(Midpoint.output++to,false)];
  tags++[(Midpoint.input++from,false);(Midpoint.output++to,true)]].
Definition program := Loop Id Machine.prev.
Definition clauses :=
 same_bit Id [] [] ++ same_bit Tail [true;false] [false] ++ same_bit Head [false] [] ++
 same_bit Machine.prev [true;false] [] ++ same_bit program [true] [].
Definition ps := paths clauses.
Theorem all_branches : Emit.complete clauses=true.
Proof. vm_compute;reflexivity. Qed.
Definition method r := close(Emit.law ps clauses r)(ltac:(destruct r;vm_compute;reflexivity)).
Definition result r := close(Emit.law_type ps clauses r)(ltac:(destruct r;vm_compute;reflexivity)).
Lemma methods r : Typed ε (method r)(result r).
Proof. destruct r;Retained.check_term. Qed.
(** Omitting either child of the successor rule leaves an assignment
    that the other child cannot rule out in the loop observation. *)
Definition child_suffices slot :=
 let r:=loop_succ in let h:=nth slot (earlier(schema r)) Graph.zero in
 found(solve(map(at_pattern h)clauses)(at_pattern(conclusion(schema r))(nth 8 clauses []))).
Example both_children_needed : child_suffices 0=false /\ child_suffices 1=false.
Proof. vm_compute;auto. Qed.
Definition fork_pat l r := Graph.node l r.
Definition nonempty := fork_pat(Graph.arg 1)(Graph.arg 2).
Definition environment more := if more:bool then nonempty else Graph.zero.
Definition specimen more := Graph.goal (lit(code program))
 (fork_pat(Graph.arg 0)(environment more))(environment(negb more)).
Definition slot more := if more:bool then 8 else 9.
Definition want (x:literal) := if snd x then NClosed top_proof else identity_bottom.
Definition finish more :=
 let j:=specimen more in let i:=slot more in
 close(nlams(map(fun k=>(k,NClosed(carrier ps)))[0;1;2]++[(34,packet ps clauses j)])
   (napps(extract_clause ps clauses j (NVar 34) i)
      (map want(at_pattern j(nth i clauses []))++[identity_bottom])))
 (ltac:(destruct more;vm_compute;reflexivity)).
Fixpoint raw (p:Graph.pat) := match p with lit t=>NClosed(Algebra.quote t)
 |Graph.arg i=>NVar i|Graph.node l r=>napps(NClosed Algebra.fork_term)[raw l;raw r] end.
Definition parameters more := map(fun i=>(i,Algebra.C))[0;1;2]++
 [(34,NApp(NClosed(Algebra.relation implications))(raw(specimen more)))].
Definition reject more := close(nlams(parameters more)
 (napps (NClosed(finish more))
 (map(fun i=>napps(NVar i)(firstn 3(coords ps clauses)))[0;1;2]++
 [napps(NVar 34)(coords ps clauses++map(fun r=>NClosed(method r))ops)])))
 (ltac:(destruct more;vm_compute;reflexivity)).
Definition target more := close(npis(parameters more)(NClosed Bottom))
 (ltac:(destruct more;reflexivity)).
Theorem rejects_change more : Typed ε (reject more)(target more).
Proof. destruct more;Retained.check_term. Qed.

Theorem run_preserves x : run program x = Machine.right x.
Proof.
 destruct x as [|fuel env];[reflexivity|]. unfold program.
 change (Machine.iterate env (fun _ a=>a) fuel=env).
 induction fuel;cbn;auto.
Qed.
Definition one_step := fork(num 1)tip.
(** Using the environment in place of the old accumulator happens to be
    equivalent for this initialization. Replacing it by the whole update
    input changes even the one-step result. *)
Definition changed := Loop Id Id.
Example changed_result : run changed one_step = fork tip(fork tip tip).
Proof. reflexivity. Qed.
Print Assumptions both_children_needed.
Print Assumptions all_branches.
Print Assumptions methods.
Print Assumptions rejects_change.
Print Assumptions run_preserves.
Print Assumptions changed_result.
