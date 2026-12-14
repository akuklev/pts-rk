(** A nonlinear substitution. The two occurrences of variable zero are
    checked at different demands. Reconstruct the whole application proof
    for the actual original Substitute output, with an arbitrary argument. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallCongruence ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticSubstitutionNodeView ArithmeticSubstitutionVariableValues
 ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornArguments
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticArgumentPruning ArithmeticCallSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram VariableCut ObservationCases ArgumentSelection.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftNodes ShiftBranches RebuildLambda RebuildBank.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation app:=(binary TApp).
Local Abbreviation varcode:=(unary TVar).
Definition twice c:=app (varcode c) (varcode c).
Definition duplicate_value G P c u y (M:derives G (models P)) (N:derives G (rawf P Natural [c;Zero]))
 (S0:derives G (rawf P Substitute [Zero;u;twice c;y])):derives G (Eq y (app u u)).
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.AppNode _ _ _ _ _ _ _ ltac:(component M) S0) as D.
 unfold ArithmeticSubstitutionNodeView.result in D;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact D].
 match goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?g) _=>
   pose (mv:=enter g n v mat);pose proof (here (ArithmeticBoundedQuantifierBlocks.context n v g) mat) as localrow end.
 pose (f:=ArithmeticClauseFormula.up 3).
 pose (P':=map_terms f P).
 assert (m:derives _ (models P')) by (shifted mv M).
 assert (num:derives _ (rawf P' Natural [f c;Zero])) by (shifted mv N).
 pose (link:=and_left _ _ _ (and_right _ _ _ localrow)).
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ localrow))) as leftrow.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ localrow))) as rightrow.
 match type of leftrow with derives ?J _=>change (derives J (rawf P' Substitute [Zero;f u;f (varcode c);Var 2])) in leftrow end.
 match type of rightrow with derives ?J _=>change (derives J (rawf P' Substitute [Zero;Var 0;f (varcode c);Var 1])) in rightrow end.
 unfold f,ArithmeticClauseFormula.up in leftrow,rightrow;rewrite ArithmeticArgumentPruning.unary_rename in leftrow,rightrow.
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
 eapply ArithmeticEquality.transitivity;[exact (and_left _ _ _ localrow)|apply ArithmeticBinaryConstructors.binary_equal].
 - eapply ArithmeticSubstitutionVariableValues.selected_value;[component m|exact num|exact leftrow].
 - eapply ArithmeticEquality.transitivity;[eapply ArithmeticSubstitutionVariableValues.selected_value;[component m|exact num|exact rightrow]|
    apply symmetry;exact link].
Defined.

Definition assemble G P a F u y q dom h ts hf es (M:derives G (models P))
 (Y:derives G (Eq y (app u u))) (Out:derives G (Le y (pool P)))
 (D:derives G (Le (pair_term dom (pair_term h ts)) (old_bound P)))
 (Q:derives G (Le q (pool P))) (X:derives G (old P Context [dom]))
 (Head:derives G (old P Tree [a;F;u;pair_term dom q;hf]))
 (Tail:derives G (new P Children [a;F;u;dom;es])) (Fit:derives G (fits P ts es)):
 derives G (found (new_bound P) (new_table P) a F y q).
Proof.
 pose (mid:=cons_fit G P h ts hf es ltac:(eapply transitive;[exact (old_field _ _ _ _ 4 Head)|component M]) Fit).
 pose (out:=pair_term dom (pair_term hf es)).
 assert (cost:derives G (fits P (pair_term dom (pair_term h ts)) out)).
 { apply cons_fit;[eapply transitive;[exact (old_field _ _ _ _ 0 X)|component M]|exact mid]. }
 apply (offer _ _ _ _ _ _ _ out),(new_subject G P Tree _ _ _ _ _ _ (symmetry _ _ _ Y)).
 apply write_app;[exact M| |apply copy;[exact M|exact X]|apply copy;[exact M|exact Head]|exact Tail].
 apply price;[exact M|cbn;lia|]. repeat split;first [exact tt|exact (destination _ _ _ _ D cost)|apply field;exact Q|
 apply field;eapply left_equality;[exact Y|exact Out]|
 apply field;eapply transitive;[first [exact (old_field _ _ _ _ 0 Head)|exact (old_field _ _ _ _ 1 Head)]|component M]].
Defined.

Definition children G P a F xs u c y q dom h ts ds (M:derives G (models P)) (N:derives G (rawf P Natural [c;Zero]))
 (Y:derives G (Eq y (app u u))) (Out:derives G (Le y (pool P))) (Q:derives G (Le q (pool P)))
 (D:derives G (Le (pair_term dom (pair_term h ts)) (old_bound P))) (X:derives G (old P Context [dom]))
 (Fn:derives G (old P Tree [a;cell F xs;varcode c;pair_term dom q;h]))
 (Args:derives G (old P Children [a;cell F xs;varcode c;dom;ts]))
 (Bank:derives G (old P Children [a;F;u;xs;ds])) : derives G (found (new_bound P) (new_table P) a F y q).
Proof.
 pose (T:=graft _ _ _ _ _ _ _ _ _ _ M N Bank Args).
 pose (H:=VariableCut.variable_cut _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(component M) ltac:(component M) N Fn Bank).
 eapply open_list;[exact T|];intros J f e mv fit tail;rewrite found_rename.
 pose proof (mv _ H) as H';rewrite found_rename,ArithmeticCallSyntax.pair_rename in H'.
 pose (P':=map_terms (rn f) P);assert (m:derives J (models P')) by (shifted mv M).
 assert (eq:derives J (Eq (rn f y) (app (rn f u) (rn f u)))) by (shifted mv Y).
 assert (out:derives J (Le (rn f y) (pool P'))) by (shifted mv Out).
 assert (tok:derives J (Le (rn f q) (pool P'))) by (shifted mv Q).
 assert (b:derives J (Le (pair_term (rn f dom) (pair_term (rn f h) (rn f ts))) (old_bound P'))) by (shifted mv D).
 assert (x:derives J (old P' Context [rn f dom])) by (shifted mv X).
 eapply (use_found J P');[exact H'|];intros K g hf push head;rewrite ArithmeticCallSyntax.pair_rename in head;
 rewrite found_rename.
 eapply (assemble K (map_terms (rn g) P') _ _ _ _ _ _ (rn g (rn f h)) (rn g (rn f ts)) hf (rn g e));
 [shifted push m|shifted push eq|shifted push out|shifted push b|shifted push tok|shifted push x|exact head|shifted push tail|
 pose proof (push _ fit) as z;rewrite fits_ren in z;exact z].
Defined.

Theorem nonlinear G P a F xs u c y q db ds (M:derives G (models P)) (N:derives G (rawf P Natural [c;Zero]))
 (S0:derives G (rawf P Substitute [Zero;u;twice c;y]))
 (O:derives G (old P Tree [a;cell F xs;twice c;q;db])) (Bank:derives G (old P Children [a;F;u;xs;ds])):
 derives G (found (new_bound P) (new_table P) a F y q).
Proof.
 pose (E:=duplicate_value _ _ _ _ _ M N S0).
 assert (out:derives G (Le y (pool P))) by (eapply transitive;[exact (raw_field _ _ _ _ 3 S0)|component M]).
 assert (tok:derives G (Le q (pool P))) by (eapply transitive;[exact (old_field _ _ _ _ 3 O)|component M]).
 pose (bound:=old_field _ _ _ _ 4 O).
 unfold twice in O;eapply ObservationProgram.inversion;[component M|exact O|].
 cbn [heads branches];repeat split;unfold branch.
 all:try solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|read_field 2];discriminate].
 match goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?g) _=>pose (mv:=enter g n v mat) end.
 pose (f:=ArithmeticClauseFormula.up 8);pose (p:=map_terms f P).
 unfold ArithmeticQuantifierBlocks.raise;rewrite found_rename.
 eapply (children _ p _ _ (f xs) (f u) (f c) _ _ (Var 5) (Var 6) (Var 7) (f ds));
 [shifted mv M|shifted mv N|shifted mv E|shifted mv out|shifted mv tok| | | | |shifted mv Bank].
 - eapply left_equality;[apply symmetry;read_field 4|shifted mv bound].
 - eapply (recursive_premise _ app_rule (raw_table P) (Succ(raw_bound P)) (old_table P) (Succ(old_bound P))
    (invoke Tree [a;cell F xs;twice c;q;db]) 0 Context [Var 5]);[cbn;lia|reflexivity|apply here].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;pair_term (Var 5) (Var 4);Var 6]).
   + split;[read_field 0|split;[read_field 1|split;[eapply ArithmeticBinaryConstructors.binary_first;read_field 2|
     split;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|read_field 3]|exact (eq_reflexivity _ _,tt)]]]].
   + eapply (recursive_premise _ app_rule (raw_table P) (Succ(raw_bound P)) (old_table P) (Succ(old_bound P))
    (invoke Tree [a;cell F xs;twice c;q;db]) 1 Tree [Var 0;Var 1;Var 2;pair_term (Var 5) (Var 4);Var 6]);[cbn;lia|reflexivity|apply here].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 3;Var 5;Var 7]).
   + split;[read_field 0|split;[read_field 1|split;[eapply ArithmeticBinaryConstructors.binary_second;read_field 2|
     repeat split;first [apply eq_reflexivity|exact tt]]]].
   + eapply (recursive_premise _ app_rule (raw_table P) (Succ(raw_bound P)) (old_table P) (Succ(old_bound P))
    (invoke Tree [a;cell F xs;twice c;q;db]) 2 Children [Var 0;Var 1;Var 3;Var 5;Var 7]);[cbn;lia|reflexivity|apply here].
Qed.
Definition parameters:=Tables (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9).
Definition sentence:=Nat.iter 16 All
 (Imp (models parameters) (Imp (rawf parameters Natural [Var 4;Zero])
 (Imp (rawf parameters Substitute [Zero;Var 5;twice (Var 4);Var 3])
 (Imp (old parameters Tree [Var 8;cell (Var 7) (Var 6);twice (Var 4);Var 2;Var 1])
 (Imp (old parameters Children [Var 8;Var 7;Var 5;Var 6;Var 0])
 (found (new_bound parameters) (new_table parameters) (Var 8) (Var 7) (Var 3) (Var 2))))))).
Theorem universal:derives [] sentence.
Proof. do 16 apply all_intro;do 5 apply imp_intro;eapply nonlinear;[do 4 apply under;apply here|do 3 apply under;apply here|
 do 2 apply under;apply here|apply under,here|apply here]. Qed.
Print Assumptions nonlinear.
Print Assumptions universal.
