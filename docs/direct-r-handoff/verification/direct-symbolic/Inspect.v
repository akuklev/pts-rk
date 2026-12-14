From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Machine Graph Run Observation.
From DirectBinder Require Import Shape.
From DirectBinary Require Import Dictionary Evaluate.
From DirectWord Require Import Trace.
From DirectLoops Require Import Bound.
From DirectAlgebra Require Import Algebra.
From DirectSymbolic Require Import Original Compare Words Address Subtree Agreement Demand Route Routed Counted Log Success Ports.
Import Core CommonCodes Structural FiniteTables ListNotations.
Infix "∙" := app (at level 29, left associativity).
Definition physical_guard p w := Compare.term ∙ Run.quote(Dictionary.number w) ∙ Shape.provide(Dictionary.number w)
 ∙ Run.quote(Dictionary.number p) ∙ Shape.provide(Dictionary.number p).
Definition all_pairs : forall p w, physical_guard p w =ᵝ if Nat.leb p w then Top else Bottom := Original.exact.
Definition real_inputs : forall q p w, accepts(Bound.test q)p w=true -> Typed ε top_proof(physical_guard p w) := Original.real_call.
Definition observer : forall n (X z h:Term nat n) p t,
 lift_closed Address.read ∙ lift_closed(Words.word p) ∙ lift_closed(Words.generated p) ∙ lift_closed(Algebra.quote t) ∙ X ∙ z ∙ h
 =ᵝ Subtree.eval z h(Subtree.pick p t) := @Subtree.selected.
Definition distinct : forall x y, x<>y -> {u:closed_term|Typed ε u(Arrow(Agreement.same x y)Bottom)} := Agreement.reject.
Definition high_cost : ~Typed ε Agreement.family (Agreement.lands 5) := Agreement.outside_success_motive.
Definition strip := Loop Id (Then (Then Tail Head) Tail).
Definition fixed_paths : forall (ps:list(list bool)),
 sigT(fun f:tree=>sigT(fun l:tree=>sig(fun r:tree=> (forall p,In p ps -> Agreement.bit(Subtree.pick p l)=Agreement.bit(Subtree.pick p r)) /\
 run strip(Machine.fork f l)=tip /\ run strip(Machine.fork f r)=num 1))) := Demand.misses.
Definition data_directed f p t X z h :
 Route.site ∙ Run.quote f ∙ Shape.provide f ∙ Words.word p ∙ Words.generated p ∙ Algebra.quote t ∙ X ∙ z ∙ h
 =ᵝ Subtree.eval z h(Subtree.pick p(run strip(Machine.fork f t))) := Routed.exact f p t X z h.
Definition actual_instruction t x w n : left x=num w -> run t x=num n ->
 (run(Evaluate.counted t)x=Evaluate.answer n true <-> n<=w) /\
 Counted.sampled n w =ᵝ if Nat.leb n w then Top else Bottom := Counted.compiler t x w n.
Definition positive_row : Typed ε Success.term
 (Π Algebra.cell (Arrow (Algebra.at_row implications V0)(lift_closed Algebra.cell))) := Success.ranked.
Definition composition := Log.writes Graph.compose.
Print Assumptions all_pairs.
Print Assumptions real_inputs.
Print Assumptions observer.
Print Assumptions distinct.
Print Assumptions high_cost.
Print Assumptions fixed_paths.
Print Assumptions data_directed.
Print Assumptions actual_instruction.
Print Assumptions positive_row.
Print Assumptions composition.
