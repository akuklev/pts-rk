(** Discharge lookup alignment from an original finite environment insertion
    at any cutoff. Construct the enlarged observer with an elementary radius. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticClauseFormula ArithmeticClauseArguments
 ArithmeticHornProofs ArithmeticHornCases ArithmeticEnvironmentInsertionProgram ArithmeticFormulaActions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFiniteSetActions ArithmeticBoundedBlockMapping.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
From ObserverSubstitution Require Import ShiftResources ShiftLookup ShiftInduction CompoundShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation insert:=ArithmeticEnvironmentInsertionProgram.fact.
Local Abbreviation insertion_model:=ArithmeticEnvironmentInsertionProgram.model.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation cell:=(binary GExtend).

Definition change_policy G P k k' E E' F F' (K:derives G (Eq k k')) (A:derives G (Eq E E'))
 (B:derives G (Eq F F')) (H:derives G (policy P k E F)):derives G (policy P k' E' F').
Proof.
 pose proof (eq_subst G k k' (policy (map_terms sh P) (Var 0) (sh E) (sh F))) as D.
 pose proof (eq_subst G E E' (policy (map_terms sh P) (sh k') (Var 0) (sh F))) as J.
 pose proof (eq_subst G F F' (policy (map_terms sh P) (sh k') (sh E') (Var 0))) as T.
 unfold inst in D,J,T;rewrite !policy_sub,!map_sh,!instantiate_shift_term in D,J,T;exact (T B (J A (D K H))).
Defined.
Definition point P B I k E F:=Imp (insert I (Succ B) k E F) (policy P k E F).
Definition level P B I k:=ArithmeticBoundedQuantifierBlocks.alls 2 B
 (point (map_terms (up 2) P) (up 2 B) (up 2 I) (up 2 k) (Var 1) (Var 0)).
Definition prop P B I:=level (map_terms sh P) (sh B) (sh I) (Var 0).
Definition prior P B I k:=ArithmeticInductionSyntax.before (prop P B I) k.
Lemma level_ren P B I k f:rename_formula f (level P B I k)=level (map_terms (rn f) P) (rn f B) (rn f I) (rn f k).
Proof. unfold level;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;unfold point;cbn [rename_formula];
 rewrite ArithmeticEnvironmentInsertionProgram.fact_rename,policy_ren,map_up_ren;cbn [rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma point_sub P B I k E F f:subst_formula f (point P B I k E F)=point (map_terms (subst_term f) P) (subst_term f B)
 (subst_term f I) (subst_term f k) (subst_term f E) (subst_term f F).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticEnvironmentInsertionProgram.fact_subst,policy_sub;reflexivity. Qed.
Lemma level_sub P B I k f:subst_formula f (level P B I k)=level (map_terms (subst_term f) P) (subst_term f B) (subst_term f I) (subst_term f k).
Proof. unfold level;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,map_up_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma prop_ren P B I f:rename_formula (lift_rename f) (prop P B I)=prop (map_terms (rn f) P) (rn f B) (rn f I).
Proof. unfold prop;rewrite level_ren,!ArithmeticFormulaActions.rename_shift;f_equal;destruct P;unfold map_terms;projections;now rewrite !ArithmeticFormulaActions.rename_shift. Qed.
Lemma prior_ren P B I k f:rename_formula f (prior P B I k)=prior (map_terms (rn f) P) (rn f B) (rn f I) (rn f k).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma inst_prop P B I k:inst k (prop P B I)=level P B I k.
Proof. unfold inst,prop;rewrite level_sub,map_sh,!instantiate_shift_term;reflexivity. Qed.
Definition use_level G P B I k E F (H:derives G (level P B I k)) (D:derives G (insert I (Succ B) k E F)):
 derives G (policy P k E F).
Proof. pose (s:=fun i=>nth i [F;E] Zero).
 assert (bound:forall i,i<2->derives G (Le (s i) B)).
 { intros [|[|i]] J;try lia;apply ArithmeticDiscreteOrder.reflects;first [exact (field_bound _ _ _ Context [k;E;F] 2 D)|exact (field_bound _ _ _ Context [k;E;F] 1 D)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G B _ s bound H) as L;rewrite point_sub,map_assign,!ArithmeticLocalAssignments.assign_up in L;exact (imp_elim _ _ _ L D).
Defined.
Local Ltac insert_field n:=
 lazymatch goal with |- derives (ArithmeticGroundHornSyntax.matrix ?c ?I ?m (ArithmeticEnvironmentInsertionProgram.query ?k ?E ?F)::_) _ =>
 let fs:=lazymatch c with ArithmeticEnvironmentInsertionProgram.base_clause=>constr:([Zero;Var 0;cell (Var 0) (Var 1)])|
 _=>constr:([Succ (Var 0);cell (Var 1) (Var 3);cell (Var 2) (Var 3)]) end in
 exact (ArithmeticClauseArguments.argument _ c I m Context fs [k;E;F] n eq_refl (here _ _)) end.

Definition step G P B I k E F (M:derives G (models P)) (IM:derives G (insertion_model B I (Succ B)))
 (H:derives G (prior P B I k)) (D:derives G (insert I (Succ B) k E F)):derives G (policy P k E F).
Proof.
 eapply ArithmeticEnvironmentInsertionProgram.cases;[|exact IM|exact D].
 cbn [ArithmeticEnvironmentInsertionProgram.program ArithmeticHornCases.branches];split;[|split;[|exact tt]];
 unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise;rewrite policy_ren.
 all:match goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?g) _=>
   pose (lift:=VariableWitness.enter g n v mat);pose proof (lift _ M) as m;rewrite models_ren in m;
   pose proof (lift _ H) as past;rewrite prior_ren in past end.
 - eapply (change_policy _ _ Zero _ (Var 0) _ (cell (Var 0) (Var 1)));[insert_field 0|insert_field 1|insert_field 2|apply base,m].
 - eapply (change_policy _ _ (Succ (Var 0)) _ (cell (Var 1) (Var 3)) _ (cell (Var 2) (Var 3)));[insert_field 0|insert_field 1|insert_field 2|].
   apply ShiftLookup.extend;[exact m|];eapply use_level.
   + match type of past with derives ?J (prior ?p ?b ?i ?k')=>pose proof (ArithmeticPrefixRules.use_row J _ k' (Var 0) past
       ltac:(eapply right_equality;[insert_field 0|apply reflexive])) as small end;rewrite inst_prop in small;exact small.
   + eapply (ArithmeticClauseArguments.premise _ ArithmeticEnvironmentInsertionProgram.step_clause I (Succ B) (ArithmeticEnvironmentInsertionProgram.query k E F) 0 Context [Var 0;Var 1;Var 2]);
     [cbn;lia|reflexivity|apply here].
Qed.
Theorem agreement G P B I k E F (M:derives G (models P)) (IM:derives G (insertion_model B I (Succ B)))
 (D:derives G (insert I (Succ B) k E F)):derives G (policy P k E F).
Proof.
 assert (L:derives G (All (prop P B I))).
 { apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply fact_bounded|apply policy_bounded]|].
   pose proof (renaming _ _ S M) as m;rewrite models_ren in m.
   pose proof (renaming _ _ S IM) as im;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in im.
   apply all_intro,imp_intro.
   match goal with |-derives (?h::?J) _=>
     assert (past:derives (h::J) (prior (map_terms sh P) (sh B) (sh I) (Var 0))) by
       (unfold prior;change (derives (h::J) (ArithmeticInductionSyntax.before (prop (map_terms (rn S) P) (rn S B) (rn S I)) (Var 0)));
        rewrite <-(prop_ren P B I S);apply here) end.
   unfold prop,level;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
   match type of past with derives ?J _=>
    pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (sh B) J _ (under _ _ _ m)) as M';
    pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (sh B) J _ (under _ _ _ im)) as IM';
    pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (sh B) J _ past) as P' end.
   unfold ArithmeticQuantifierBlocks.raise in M',IM',P';rewrite models_ren in M';rewrite ArithmeticEnvironmentInsertionProgram.model_rename in IM';match type of P' with derives ?C _=>change (derives C (rename_formula (fun j=>2+j) (prior (map_terms sh P) (sh B) (sh I) (Var 0)))) in P' end;rewrite prior_ren in P'.
   eapply step;[apply under;exact M'|apply under;exact IM'|apply under;exact P'|apply here]. }
 pose proof (all_elim _ _ k L) as at_k;rewrite inst_prop in at_k;exact (use_level _ _ _ _ _ _ _ at_k D).
Qed.
Theorem shift G P B I k a E F t y q d tag (M:derives G (models P)) (IM:derives G (insertion_model B I (Succ B)))
 (D:derives G (insert I (Succ B) k E F)) (Fit:derives G (Le F (pool P)))
 (O:derives G (old P (op tag) [a;E;t;q;d])) (S0:derives G (rawf P Shift [k;t;y])):
 derives G (new P (op tag) [a;F;y;q;d]).
Proof. eapply CompoundShift.transport;[exact M|exact O|exact S0|apply and_intro;[apply seed,Fit|eapply agreement;eassumption]]. Qed.

Definition common W V F:=Add W (Add V F).
Definition radius W V F:=ceiling (Tables W Zero V Zero Zero Zero (common W V F)).
Definition chosen W R V H F J:=Tables W R V H (radius W V F) J (common W V F).
Definition realized tag W R V F a y q d:=BEx (ArithmeticFiniteSetActions.capacity (Succ (radius W V F)))
 (And (ObservationProgram.model (sh (radius W V F)) (sh R) (Succ (sh W)) (Var 0))
 (fact (Var 0) (Succ (sh (radius W V F))) (op tag) [sh a;sh F;sh y;sh q;sh d])).
Definition common_last G W V F:derives G (Le F (common W V F)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition ready G W R V H F J (M:derives G (model W R (Succ W)))
 (O:derives G (ObservationProgram.model V R (Succ W) H)) (N:derives G (ObservationProgram.model (radius W V F) R (Succ W) J)):
 derives G (models (chosen W R V H F J)).
Proof. apply and_intro;[exact M|apply and_intro;[exact O|apply and_intro;[exact N|apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|
 apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|apply reflexive]]]]]. Defined.
Theorem construct G tag W R V H B I k a E F t y q d
 (M:derives G (model W R (Succ W))) (O:derives G (ObservationProgram.model V R (Succ W) H))
 (IM:derives G (insertion_model B I (Succ B))) (Ins:derives G (insert I (Succ B) k E F))
 (D:derives G (fact H (Succ V) (op tag) [a;E;t;q;d])) (Row:derives G (fact R (Succ W) Shift [k;t;y])):
 derives G (realized tag W R V F a y q d).
Proof.
 unfold realized;eapply (ArithmeticBoundedBlockMapping.map_block 1);[|exact (ObservationProgram.build_table G (radius W V F) R (Succ W))].
 apply and_intro;[apply here|].
 match goal with |-derives (?h::ArithmeticBoundedQuantifierBlocks.context 1 ?b ?g) _ =>
  pose (mv:=VariableWitness.enter g 1 b h) end.
 eapply (shift _ (chosen (sh W) (sh R) (sh V) (sh H) (sh F) (Var 0)) (sh B) (sh I) (sh k) (sh a) (sh E) (sh F) (sh t) (sh y) (sh q) (sh d) tag).
 - apply ready;[pose proof (mv _ M) as m;rewrite model_rename in m;exact m|
                pose proof (mv _ O) as m;rewrite ArgumentSelection.model_rename in m;exact m|apply here].
 - pose proof (mv _ IM) as m;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in m;exact m.
 - pose proof (mv _ Ins) as m;rewrite ArithmeticEnvironmentInsertionProgram.fact_rename in m;exact m.
 - apply common_last.
 - pose proof (mv _ D) as m;rewrite fact_rename in m;exact m.
 - pose proof (mv _ Row) as m;rewrite fact_rename in m;exact m.
Qed.
Definition sentence tag:=Nat.iter 14 All
 (Imp (model (Var 13) (Var 12) (Succ (Var 13)))
 (Imp (ObservationProgram.model (Var 11) (Var 12) (Succ (Var 13)) (Var 10))
 (Imp (insertion_model (Var 9) (Var 8) (Succ (Var 9)))
 (Imp (insert (Var 8) (Succ (Var 9)) (Var 7) (Var 5) (Var 4))
 (Imp (fact (Var 10) (Succ (Var 11)) (op tag) [Var 6;Var 5;Var 3;Var 1;Var 0])
 (Imp (fact (Var 12) (Succ (Var 13)) Shift [Var 7;Var 3;Var 2])
 (realized tag (Var 13) (Var 12) (Var 11) (Var 4) (Var 6) (Var 2) (Var 1) (Var 0)))))))).
Theorem universal tag:derives [] (sentence tag).
Proof. do 14 apply all_intro;do 6 apply imp_intro;eapply construct;
 [do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Print Assumptions agreement.
Print Assumptions construct.
Print Assumptions universal.
