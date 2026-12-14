(** Contract an arbitrary redex whose body is certified as a shifted term. The Shift and Substitute rows can belong to different original models. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticClauseFormula ArithmeticClauseArguments
 ArithmeticHornProofs ArithmeticHornCases ArithmeticEnvironmentInsertionProgram ArithmeticFormulaActions
 ArithmeticShiftCancellation ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticFactTransport ArithmeticCallCongruence ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFiniteSetActions ArithmeticBoundedBlockMapping.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection VariableCut ObservationCases.
From ObserverSubstitution Require Import VariableWitness PullInduction PullShift PullInsertion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation insert:=ArithmeticEnvironmentInsertionProgram.fact.
Local Abbreviation insertion_model:=ArithmeticEnvironmentInsertionProgram.model.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation cell:=(binary GExtend).


Theorem substituted G tag W R Z T V H B I k E F a u b v y q d
 (raw:derives G (model W R (Succ W))) (cutmodel:derives G (model Z T (Succ Z)))
 (obs:derives G (ObservationProgram.model V R (Succ W) H))
 (im:derives G (insertion_model B I (Succ B))) (ins:derives G (insert I (Succ B) k E F))
 (shift:derives G (fact R (Succ W) Shift [k;u;b])) (cut:derives G (fact T (Succ Z) Substitute [k;v;b;y]))
 (seen:derives G (fact H (Succ V) (op tag) [a;F;b;q;d])):derives G (fact H (Succ V) (op tag) [a;E;y;q;d]).
Proof.
 pose (eq:=ArithmeticShiftCancellation.cross_model G W R Z T k v u b y raw cutmodel shift cut).
 eapply (ArithmeticFactTransport.transport _ _ _ _ [a;E;u;q;d]);[repeat split;first [apply symmetry;exact eq|apply eq_reflexivity|exact tt]|].
 exact (PullInsertion.same_table G tag W R V H B I k a E F u b q d raw obs im ins shift seen).
Qed.
Lemma body G W R Z T V H a E A u b v y q xs df
 (raw:derives G (model W R (Succ W))) (cutmodel:derives G (model Z T (Succ Z)))
 (obs:derives G (ObservationProgram.model V R (Succ W) H))
 (shift:derives G (fact R (Succ W) Shift [Zero;u;b])) (cut:derives G (fact T (Succ Z) Substitute [Zero;v;b;y]))
 (head:derives G (observes V H a E (binary TLam A b) (pair_term xs q) df)):derives G (found V H a E y q).
Proof.
 pose (eq:=ArithmeticShiftCancellation.cross_model G W R Z T Zero v u b y raw cutmodel shift cut).
 eapply ex_elim;[eapply VariableCut.lambda_body;[exact obs|exact head]|].
 unfold shift_formula;rewrite found_rename;apply (offer _ _ _ _ _ _ _ (Var 0)).
 eapply (ArithmeticFactTransport.transport _ _ _ _ [sh a;sh E;sh u;sh q;Var 0]);[repeat split;first [apply eq_reflexivity|apply symmetry,under;exact (renaming _ _ S eq)|exact tt]|].
 eapply (PullShift.same_table _ true (sh W) (sh R) (sh V) (sh H) (sh a) (sh E) (sh xs) (sh u) (sh b) (sh q) (Var 0)).
 - pose proof (renaming _ _ S raw) as m;rewrite model_rename in m;apply under,m.
 - pose proof (renaming _ _ S obs) as m;rewrite ArgumentSelection.model_rename in m;apply under,m.
 - pose proof (renaming _ _ S shift) as r;rewrite fact_rename in r;apply under,r.
 - unfold found;unfold sh;rewrite <-ArithmeticBinaryConstructors.binary_rename;eapply and_right,here.
Qed.
Theorem contract G W R Z T V H a E A u b v y q d
 (raw:derives G (model W R (Succ W))) (cutmodel:derives G (model Z T (Succ Z)))
 (obs:derives G (ObservationProgram.model V R (Succ W) H))
 (shift:derives G (fact R (Succ W) Shift [Zero;u;b])) (cut:derives G (fact T (Succ Z) Substitute [Zero;v;b;y]))
 (redex:derives G (observes V H a E (binary TApp (binary TLam A b) v) q d)):derives G (found V H a E y q).
Proof.
 eapply ObservationProgram.inversion;[exact obs|exact redex|].
 cbn [heads branches];repeat split;unfold branch.
 all:try solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|read_field 2];discriminate].
 unfold ArithmeticQuantifierBlocks.raise;rewrite found_rename.
 match goal with |-derives (?mat::?ctx) _=>pose (mv:=enter G 8 V mat) end.
 set (f:=fun z=>8+z).
 eapply (body _ (rn f W) (rn f R) (rn f Z) (rn f T) (rn f V) (rn f H)
  (rn f a) (rn f E) (rn f A) (rn f u) (rn f b) (rn f v) (rn f y) (rn f q) (Var 5) (Var 6));
 [moved mv raw|moved mv cutmodel|moved mv obs|moved mv shift|moved mv cut|].
 eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;pair_term (Var 5) (Var 4);Var 6]).
 - split;[read_field 0|split;[read_field 1|split]].
   + eapply ArithmeticBinaryConstructors.binary_first;read_field 2.
   + split;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|read_field 3]|split;[apply eq_reflexivity|exact tt]].
 - eapply (recursive_premise _ app_rule R (Succ W) H (Succ V) (invoke Tree [a;E;binary TApp (binary TLam A b) v;q;d])
     1 Tree [Var 0;Var 1;Var 2;pair_term (Var 5) (Var 4);Var 6]);[cbn;lia|reflexivity|apply here].
Qed.
Definition sentence:=let W:=Var 14 in let R:=Var 13 in let Z:=Var 12 in let T:=Var 11 in let V:=Var 10 in let H:=Var 9 in
 let a:=Var 8 in let E:=Var 7 in let A:=Var 6 in let u:=Var 5 in let b:=Var 4 in let v:=Var 3 in let y:=Var 2 in let q:=Var 1 in let d:=Var 0 in
 Nat.iter 15 All (Imp (model W R (Succ W)) (Imp (model Z T (Succ Z)) (Imp (ObservationProgram.model V R (Succ W) H)
 (Imp (fact R (Succ W) Shift [Zero;u;b]) (Imp (fact T (Succ Z) Substitute [Zero;v;b;y])
 (Imp (observes V H a E (binary TApp (binary TLam A b) v) q d) (found V H a E y q))))))).
Theorem universal:derives [] sentence.
Proof. do 15 apply all_intro;do 6 apply imp_intro;eapply contract;
 [do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Print Assumptions substituted.
Print Assumptions universal.
