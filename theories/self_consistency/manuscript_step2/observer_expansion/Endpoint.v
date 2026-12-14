(** Construct the output observer inside EA at the stated width. *)
From Stdlib Require Import List.
From ObserverExpansion Require Export Duplicate.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedBlockMapping ArithmeticFiniteSetActions ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.
From PTSrk.FiniteObservations Require Import ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sh:=shift_term.
Local Abbreviation dup j:=(binary TApp (unary TVar j)(unary TVar j)).
Definition output W R B a E A j u q:=BEx (ArithmeticFiniteSetActions.capacity (Succ(size B)))
 (And(ObservationProgram.model(sh(size B))(sh R)(Succ(sh W))(Var 0))
 (expanded(sh(size B))(Var 0)(sh a)(sh E)(sh A)(dup(sh j))(sh u)(sh q))).
Theorem construct G W R V H B a E A j u y q d
 (raw:derives G(model W R(Succ W)))(incoming:derives G(ObservationProgram.model V R(Succ W)H))
 (fit:derives G(Le V B))(ann:derives G(Le A B))(index:derives G(Le j B))
 (idx:derives G(fact R(Succ W) Natural[j;Zero]))
 (cut:derives G(fact R(Succ W) Substitute[Zero;u;dup j;y]))
 (typed:derives G(fact H(Succ V) Scope[q]))(checked:derives G(observes V H a E y q d)):
 derives G(output W R B a E A j u q).
Proof. unfold output;eapply (ArithmeticBoundedBlockMapping.map_block 1);[|exact(ObservationProgram.build_table G (size B) R (Succ W))].
 apply and_intro;[apply here|].
 match goal with |-derives (?P::?C) _=>pose(mv:=under_block 1 G (ArithmeticFiniteSetActions.capacity(Succ(size B))) P) end.
 eapply (Duplicate.from_contractum _ (sh W)(sh R)(sh V)(sh H) _ _ (sh B) _ _ _ _ _ (sh y) _ (sh d)).
 - pose proof(mv _ raw) as h;rewrite model_rename in h;exact h.
 - pose proof(mv _ incoming) as h;rewrite ArgumentSelection.model_rename in h;exact h.
 - apply here.
 - exact(mv _ fit).
 - exact(mv _ ann).
 - exact(mv _ index).
 - unfold sh;rewrite size_ren;apply reflexive.
 - pose proof(mv _ idx) as h;rewrite fact_rename in h;exact h.
 - pose proof(mv _ cut) as h;rewrite fact_rename in h;exact h.
 - pose proof(mv _ typed) as h;rewrite fact_rename in h;exact h.
 - pose proof(mv _ checked) as h;unfold observes in h;rewrite fact_rename in h;exact h.
Qed.
Definition sentence:=let W:=Var 12 in let R:=Var 11 in let V:=Var 10 in let H:=Var 9 in
 let B:=Var 8 in let a:=Var 7 in let E:=Var 6 in let A:=Var 5 in let j:=Var 4 in
 let u:=Var 3 in let y:=Var 2 in let q:=Var 1 in let d:=Var 0 in Nat.iter 13 All
 (Imp(model W R(Succ W))(Imp(ObservationProgram.model V R(Succ W)H)
 (Imp(Le V B)(Imp(Le A B)(Imp(Le j B)(Imp(fact R(Succ W) Natural[j;Zero])
 (Imp(fact R(Succ W) Substitute[Zero;u;dup j;y])(Imp(fact H(Succ V) Scope[q])
 (Imp(observes V H a E y q d)(output W R B a E A j u q)))))))))).
Theorem universal:derives [] sentence.
Proof. do 13 apply all_intro;do 9 apply imp_intro;eapply construct;
 first[apply here|do 1 apply under;apply here|do 2 apply under;apply here|do 3 apply under;apply here|
 do 4 apply under;apply here|do 5 apply under;apply here|do 6 apply under;apply here|do 7 apply under;apply here|do 8 apply under;apply here]. Qed.
Print Assumptions universal.
