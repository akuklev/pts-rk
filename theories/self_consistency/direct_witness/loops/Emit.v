(** Each child packet is opened once. All of its logical clauses are in
    scope while the parent constructs the result at the same answer type. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Graph Machine Run.
From DirectLoops Require Import Paths Search.
Import Core CommonCodes Structural FiniteTables ListNotations.
Definition evidence w := match w with yes_top=>NClosed top_proof|no_bottom=>identity_bottom|variable i=>NVar i end.
Fixpoint term ps t := match t with
 |conflict pos neg=>NApp(evidence neg)(evidence pos)
 |invoke i ws=>napps(NVar(4*i+101))(map evidence ws++[identity_bottom])
 |split_on a i pos no=>NApp(NLam i (neg(atom ps a))(term ps no))(NLam i (atom ps a)(term ps pos))
 end.
Definition inputs cs r := flat_map(fun p=>map(at_pattern p)cs)(earlier(schema r)).
Definition decisions cs r := map (fun c=>solve(inputs cs r)(at_pattern(conclusion(schema r))c)) cs.
Definition found {A} (x:option A) := match x with Some _=>true|None=>false end.
Definition complete cs := forallb(fun r=>forallb found(decisions cs r)) ops.
Definition denied ps c code := nlams (arguments ps c)(match code with Some p=>term ps p|None=>NVar 99 end).
Definition children ps cs r := map (fun i=>(i,NClosed(carrier ps)))(Run.args r) ++
 List.combine(Run.hypotheses r)(map(packet ps cs)(earlier(schema r))).
Fixpoint open_children ps cs (hs:list (nat*pat)) offset result := match hs with
 |[]=>result|(i,p)::rest=>let es:=entries ps cs p in
 napps(NVar i)[NVar 40;nlams(map(fun x=>(4*fst x+101,snd x))(numbered offset es))
 (open_children ps cs rest (offset+length cs) result)] end.
Definition law ps cs r :=
 let tests:=map(at_pattern(conclusion(schema r)))cs in
 let answers:=map (fun c=>denied ps c(solve(inputs cs r)c)) tests in
 nlams(children ps cs r++[(40,NSort 3);(41,fold_right nArrow(NVar 40)(map(denial ps)tests))])
 (open_children ps cs (List.combine(Run.hypotheses r)(earlier(schema r)))0(napps(NVar 41)answers)).
Definition law_type ps cs r := npis(children ps cs r)(packet ps cs(conclusion(schema r))).
