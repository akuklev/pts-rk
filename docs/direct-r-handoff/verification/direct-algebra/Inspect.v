From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Graph Observation.
From DirectBinder Require Import Shape.
From DirectBinary Require Import Language.
From DirectPremise Require Import Hybrid Small.
From DirectAlgebra Require Import Algebra Comparison Nil Midpoint Raise Rigidity Six Published.
Import Core CommonCodes.
Definition low_collision A f x y : Typed ε A (𝓤 0) -> Typed ε f (Arrow A A) ->
 Typed ε x A -> Typed ε y A -> ~x =ᵝ y -> app f x =ᵝ app f y ->
 forall z w:closed_term,app f z =ᵝ app f w := Rigidity.collision A f x y.
Definition impossible_table A f s : Typed ε A (𝓤 0) -> Typed ε f (Arrow A(Arrow A A)) ->
 (forall i,i<6 -> Typed ε (s i) A) ->
 (forall i j,i<6 -> j<6 -> app(app f(s i))(s j) =ᵝ s(Small.delta i j)) ->
 (~s 4 =ᵝ s 5) -> False := Six.no_small_table A f s.
Definition execution k p x : {h:closed_term|Typed ε h
 (Algebra.at_row k(Algebra.quote(claim p x (run p x))))} := Algebra.evaluation k p x.
Definition any_fork k p := Π Algebra.cell (Π (lift_closed Algebra.cell) (Π (lift_closed Algebra.cell)
 (Arrow(Algebra.at_row k(Algebra.join(lift_closed(Algebra.quote(code p)))
 (Algebra.join (var(fsucc(fsucc fzero)))(Algebra.join (var(fsucc fzero)) V0))))(lift_closed Bottom)))).
Definition nil_fails : Typed ε Nil.refuter (any_fork shallow Machine.Nil) := Nil.rejects_any_fork.
Definition sequence_fails : Typed ε Midpoint.refuter (any_fork implications (Then Machine.Nil Id)) :=
 Midpoint.rejects_any_fork.
Definition ground_forward k j : {f:closed_term|Typed ε f
 (Arrow(Algebra.at_row k(Algebra.quote j))(Run.proof_at(Run.quote j)))} := Comparison.from_row k j.
Definition every_pair k q p w : {f:closed_term|Typed ε f
 (Arrow(Published.observation k q p w)(Arrow(Hybrid.classifier q)Bottom))} := Published.specialize k q p w.
Definition literal_use k p w (ok:accepts Observation.Published.A p w=true) t
 (T:Typed ε t(Hybrid.classifier Op.BottomQuery)) : Typed ε
 (app(proj1_sig(Published.attack k Op.BottomQuery p w ok))t)Bottom := Published.use_bottom k p w ok t T.
Definition reverse_cost f (F:Typed ε f(Arrow(Run.proof_at(Run.quote(claim Machine.Nil tip(num 1))))
 (Algebra.row(Algebra.quote(claim Machine.Nil tip(num 1)))))) : {h:closed_term|Typed ε h
 (Arrow(Run.proof_at(Run.quote(claim Machine.Nil tip(num 1))))Bottom)} := Published.needed f F.
Definition canonical t : Raise.promote(Run.quote t)(Shape.provide t) =ᵝ Algebra.quote t := Raise.canonical t.
Print Assumptions low_collision.
Print Assumptions impossible_table.
Print Assumptions execution.
Print Assumptions nil_fails.
Print Assumptions sequence_fails.
Print Assumptions ground_forward.
Print Assumptions every_pair.
Print Assumptions literal_use.
Print Assumptions reverse_cost.
Print Assumptions canonical.
