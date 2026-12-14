From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Graph Machine Run Observation.
From DirectBinary Require Import Language Formula Evaluate.
From DirectBinder Require Import Shape.
From DirectAlgebra Require Import Algebra Published.
From DirectLoops Require Import Bound Collision Controls Accumulator Slice Target.
Import Core CommonCodes.
Definition input_type (swapped:bool) :=
 let full:=Algebra.join(var(fsucc fzero))V0 in let empty:=lift_closed(Algebra.quote tip) in
 Π Algebra.cell(Π(lift_closed Algebra.cell)(Π(lift_closed Algebra.cell)
 (Arrow(Algebra.at_row implications(Algebra.join(lift_closed(Algebra.quote(code(Loop Id(Then Tail Head)))))
 (Algebra.join(Algebra.join(var(fsucc(fsucc fzero)))(if swapped then full else empty))
              (if swapped then empty else full))))(lift_closed Bottom)))).
Definition empty_preserved : Typed ε (Accumulator.reject false)(input_type false) := Accumulator.rejects_change false.
Definition fork_preserved : Typed ε (Accumulator.reject true)(input_type true) := Accumulator.rejects_change true.
Definition both_premises : Controls.rows tip=(false::true::false::nil)%list /\
 Controls.rows(num 1)=(true::false::false::nil)%list := Controls.countermodels.
Definition input_matters (s:nat->nat) q (d:nat->nat->bool) : (forall p,s p<q) ->
 ~(forall p w,d(s p)w=accepts Observation.Published.ProofTrace p w) := Collision.no_finite_reader s q d.
Definition signed_graph e f z (bounded:forall n,Collision.fold e f(num n)<z) :
 exists i j w, let g:=fun p=>Collision.fold e f(claim(Evaluate.compiler(query Op.ProofQuery))(Machine.input p w)(num 1)) in
 g(Bound.number i)=g(Bound.number j) /\ accepts Observation.Published.ProofTrace(Bound.number i)w=true /\
 accepts Observation.Published.ProofTrace(Bound.number j)w=false := Collision.graph_collision e f z bounded.
Definition bounded_reader op w : Typed ε (Slice.reader op w)(Π Run.cell(Arrow(Shape.G V0)(𝓤 1))) := Slice.reader_typed op w.
Definition bound_first p w : app(app(Slice.reader Op.ProofQuery w)(Run.quote(num p)))(Shape.provide(num p)) =ᵝ
 DirectPremise.Realization.flag(accepts Observation.Published.ProofTrace p w) := Slice.reader_exact Op.ProofQuery w p.
Definition new_rank : Typed ε (Target.classifier Op.BottomQuery)(𝓤 9) := Target.ranked Op.BottomQuery.
Definition standard q p w : {f:closed_term|Typed ε f
 (Arrow(Published.observation implications q p w)(Arrow(Target.classifier q)Bottom))} := Target.instance q p w.
Definition published_bottom p w (yes:accepts Observation.Published.A p w=true) t (has:Typed ε t(Target.classifier Op.BottomQuery)) :
 Typed ε (app(proj1_sig(Target.attack Op.BottomQuery p w yes))t) Bottom := Target.use_bottom p w yes t has.
Print Assumptions empty_preserved.
Print Assumptions fork_preserved.
Print Assumptions both_premises.
Print Assumptions input_matters.
Print Assumptions signed_graph.
Print Assumptions bounded_reader.
Print Assumptions bound_first.
Print Assumptions new_rank.
Print Assumptions standard.
Print Assumptions published_bottom.
