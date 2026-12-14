(** Retraction across an arbitrary certified environment insertion. E is the environment before insertion, F the environment after it. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticClauseFormula ArithmeticClauseArguments
 ArithmeticHornProofs ArithmeticHornCases ArithmeticEnvironmentInsertionProgram ArithmeticFormulaActions
 ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFiniteSetActions ArithmeticBoundedBlockMapping.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
From ObserverSubstitution Require Import ShiftResources ShiftLookup ShiftInduction PullResources PullLookup PullInduction PullShift.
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
 (B:derives G (Eq F F')) (H:derives G (aligned P k E F)):derives G (aligned P k' E' F').
Proof.
 pose proof (eq_subst G k k' (aligned (map_terms sh P) (Var 0) (sh E) (sh F))) as D.
 pose proof (eq_subst G E E' (aligned (map_terms sh P) (sh k') (Var 0) (sh F))) as J.
 pose proof (eq_subst G F F' (aligned (map_terms sh P) (sh k') (sh E') (Var 0))) as T.
 unfold inst in D,J,T;rewrite !aligned_sub,!map_sh,!instantiate_shift_term in D,J,T;exact (T B (J A (D K H))).
Defined.
Definition point P B I k E F:=Imp (insert I (Succ B) k E F) (aligned P k F E).
Definition level P B I k:=ArithmeticBoundedQuantifierBlocks.alls 2 B
 (point (map_terms (up 2) P) (up 2 B) (up 2 I) (up 2 k) (Var 1) (Var 0)).
Definition prop P B I:=level (map_terms sh P) (sh B) (sh I) (Var 0).
Definition prior P B I k:=ArithmeticInductionSyntax.before (prop P B I) k.
Lemma level_ren P B I k f:rename_formula f (level P B I k)=level (map_terms (rn f) P) (rn f B) (rn f I) (rn f k).
Proof. unfold level;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;unfold point;cbn [rename_formula];
 rewrite ArithmeticEnvironmentInsertionProgram.fact_rename,aligned_ren,map_up_ren;cbn [rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma point_sub P B I k E F f:subst_formula f (point P B I k E F)=point (map_terms (subst_term f) P) (subst_term f B)
 (subst_term f I) (subst_term f k) (subst_term f E) (subst_term f F).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticEnvironmentInsertionProgram.fact_subst,aligned_sub;reflexivity. Qed.
Lemma level_sub P B I k f:subst_formula f (level P B I k)=level (map_terms (subst_term f) P) (subst_term f B) (subst_term f I) (subst_term f k).
Proof. unfold level;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,map_up_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma prop_ren P B I f:rename_formula (lift_rename f) (prop P B I)=prop (map_terms (rn f) P) (rn f B) (rn f I).
Proof. unfold prop;rewrite level_ren,!ArithmeticFormulaActions.rename_shift;f_equal;destruct P;unfold map_terms;projections;now rewrite !ArithmeticFormulaActions.rename_shift. Qed.
Lemma prior_ren P B I k f:rename_formula f (prior P B I k)=prior (map_terms (rn f) P) (rn f B) (rn f I) (rn f k).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma inst_prop P B I k:inst k (prop P B I)=level P B I k.
Proof. unfold inst,prop;rewrite level_sub,map_sh,!instantiate_shift_term;reflexivity. Qed.
Definition use_level G P B I k E F (H:derives G (level P B I k)) (D:derives G (insert I (Succ B) k E F)):
 derives G (aligned P k F E).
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

Definition step G P B I k E F (M:derives G (ready P)) (IM:derives G (insertion_model B I (Succ B)))
 (H:derives G (prior P B I k)) (D:derives G (insert I (Succ B) k E F)):derives G (aligned P k F E).
Proof.
 eapply ArithmeticEnvironmentInsertionProgram.cases;[|exact IM|exact D].
 cbn [ArithmeticEnvironmentInsertionProgram.program ArithmeticHornCases.branches];split;[|split;[|exact tt]];
 unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise;rewrite aligned_ren.
 all:match goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?g) _=>
   pose (lift:=VariableWitness.enter g n v mat);pose proof (lift _ M) as m;rewrite ready_ren in m;
   pose proof (lift _ H) as past;rewrite prior_ren in past end.
 - eapply (change_policy _ _ Zero _ (cell (Var 0) (Var 1)) _ (Var 0));[insert_field 0|insert_field 2|insert_field 1|apply and_intro;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|apply base,m]].
 - eapply (change_policy _ _ (Succ (Var 0)) _ (cell (Var 2) (Var 3)) _ (cell (Var 1) (Var 3)));[insert_field 0|insert_field 2|insert_field 1|].
   apply after_binder;[exact m|];eapply use_level.
   + match type of past with derives ?J (prior ?p ?b ?i ?k')=>pose proof (ArithmeticPrefixRules.use_row J _ k' (Var 0) past
       ltac:(eapply right_equality;[insert_field 0|apply reflexive])) as small end;rewrite inst_prop in small;exact small.
   + eapply (ArithmeticClauseArguments.premise _ ArithmeticEnvironmentInsertionProgram.step_clause I (Succ B) (ArithmeticEnvironmentInsertionProgram.query k E F) 0 Context [Var 0;Var 1;Var 2]);
     [cbn;lia|reflexivity|apply here].
Qed.
Theorem agreement G P B I k E F (M:derives G (ready P)) (IM:derives G (insertion_model B I (Succ B)))
 (D:derives G (insert I (Succ B) k E F)):derives G (aligned P k F E).
Proof.
 assert (L:derives G (All (prop P B I))).
 { apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_and;[constructor|apply policy_bounded]]|].
   pose proof (renaming _ _ S M) as m;rewrite ready_ren in m.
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
   unfold ArithmeticQuantifierBlocks.raise in M',IM',P';rewrite ready_ren in M';rewrite ArithmeticEnvironmentInsertionProgram.model_rename in IM';match type of P' with derives ?C _=>change (derives C (rename_formula (fun j=>2+j) (prior (map_terms sh P) (sh B) (sh I) (Var 0)))) in P' end;rewrite prior_ren in P'.
   eapply step;[apply under;exact M'|apply under;exact IM'|apply under;exact P'|apply here]. }
 pose proof (all_elim _ _ k L) as at_k;rewrite inst_prop in at_k;exact (use_level _ _ _ _ _ _ _ at_k D).
Qed.
Theorem shift G P B I k a E F t y q d tag (M:derives G (ready P)) (IM:derives G (insertion_model B I (Succ B)))
 (D:derives G (insert I (Succ B) k E F))
 (O:derives G (old P (op tag) [a;F;y;q;d])) (S0:derives G (rawf P Shift [k;t;y])):
 derives G (new P (op tag) [a;E;t;q;d]).
Proof. eapply PullShift.transport;[exact M|exact O|exact S0|eapply agreement;eassumption]. Qed.

Print Assumptions agreement.
Print Assumptions shift.

Theorem same_table G tag W R V H B I k a E F u w q d
 (M:derives G (model W R (Succ W))) (O:derives G (ObservationProgram.model V R (Succ W) H))
 (IM:derives G (insertion_model B I (Succ B))) (D:derives G (insert I (Succ B) k E F))
 (S0:derives G (fact R (Succ W) Shift [k;u;w])) (T:derives G (fact H (Succ V) (op tag) [a;F;w;q;d])):
 derives G (fact H (Succ V) (op tag) [a;E;u;q;d]).
Proof. exact (shift G (same W R V H) B I k a E F u w q d tag (in_place _ _ _ _ _ M O) IM D T S0). Qed.
Definition sentence tag:=let W:=Var 13 in let R:=Var 12 in let V:=Var 11 in let H:=Var 10 in
 let B:=Var 9 in let I:=Var 8 in let k:=Var 7 in let a:=Var 6 in let E:=Var 5 in let F:=Var 4 in
 let u:=Var 3 in let w:=Var 2 in let q:=Var 1 in let d:=Var 0 in Nat.iter 14 All
 (Imp (model W R (Succ W)) (Imp (ObservationProgram.model V R (Succ W) H)
 (Imp (insertion_model B I (Succ B)) (Imp (insert I (Succ B) k E F)
 (Imp (fact R (Succ W) Shift [k;u;w]) (Imp (fact H (Succ V) (op tag) [a;F;w;q;d])
 (fact H (Succ V) (op tag) [a;E;u;q;d]))))))).
Theorem universal tag:derives [] (sentence tag).
Proof. do 14 apply all_intro;do 6 apply imp_intro;eapply same_table;
 [do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Print Assumptions universal.
