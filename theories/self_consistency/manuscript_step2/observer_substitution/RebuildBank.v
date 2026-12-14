(** Reconstruct all the demands of a selected variable in one application.
    Each occurrence selects its own argument proof from the supplied bank.
    The new list code is built inside EA by bounded induction on the old list. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticDigitSubstitution ArithmeticFormulaActions
 ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticEnvironmentLiftBudget ArithmeticCallEnvelope ArithmeticPolynomialTermEnvelope ArithmeticPairEnvelope
 ArithmeticExponentLaws ArithmeticAdditionCancellation ArithmeticSubstitutionVariableValues.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases VariableCut ArgumentSelection.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup ShiftInduction ShiftNodes ShiftBranches RebuildLambda.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation sh:=shift_term.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation varcode:=(unary TVar).
Definition rebuilt P a F u qs d:=BEx (Exp (exponent P))
 (And (fits (map_terms sh P) (sh d) (Var 0)) (new (map_terms sh P) Children [sh a;sh F;sh u;sh qs;Var 0])).
Lemma rebuilt_ren P a F u qs d f:rename_formula f (rebuilt P a F u qs d)=
 rebuilt (map_terms (rn f) P) (rn f a) (rn f F) (rn f u) (rn f qs) (rn f d).
Proof. unfold rebuilt,BEx,new;cbn [rename_formula];rewrite fits_ren,fact_rename;cbn [map rename_term].
 unfold fits;destruct P;unfold map_terms;projections;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma rebuilt_sub P a F u qs d f:subst_formula f (rebuilt P a F u qs d)=
 rebuilt (map_terms (subst_term f) P) (subst_term f a) (subst_term f F) (subst_term f u) (subst_term f qs) (subst_term f d).
Proof. unfold rebuilt,BEx,new;cbn [subst_formula];rewrite fits_sub,fact_subst;cbn [map subst_term].
 unfold fits;destruct P;unfold map_terms;projections;rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Definition save G P a F u qs d e (D:derives G (Le d (old_bound P))) (Fit:derives G (fits P d e))
 (H:derives G (new P Children [a;F;u;qs;e])):derives G (rebuilt P a F u qs d).
Proof.
 apply (ex_intro _ _ e);unfold inst;cbn [subst_formula];rewrite fits_sub,map_sh;unfold new;rewrite fact_subst;
 cbn [map subst_term replace_zero map_terms ShiftResources.new_bound ShiftResources.new_table];rewrite !instantiate_shift_term.
 apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (destination _ _ _ _ D Fit)]|apply and_intro;assumption].
Defined.
Definition open_list G P a F u qs d goal (L:derives G (rebuilt P a F u qs d))
 (go:forall J f e,extension G J f->derives J (fits (map_terms (rn f) P) (rn f d) e)->
  derives J (new (map_terms (rn f) P) Children [rn f a;rn f F;rn f u;rn f qs;e])->derives J (rename_formula f goal)):derives G goal.
Proof. eapply ex_elim;[exact L|];eapply (go _ S (Var 0));[intros Z H;apply under;exact (renaming _ _ S H)|
 eapply and_left,and_right,here|eapply and_right,and_right,here]. Defined.
Definition cons_fit G P h tl s e (B:derives G (Le s (pool P))) (F:derives G (fits P tl e)):
 derives G (fits P (pair_term h tl) (pair_term s e)).
Proof.
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticEnvironmentLiftBudget.monotone,ArithmeticPairDeductions.right_bound|].
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticEnvironmentLiftBudget.step_budget|].
 eapply ArithmeticCallEnvelope.enlarge;[apply (ArithmeticPolynomialTermEnvelope.depth_monotone 1 3);lia|].
 apply ArithmeticPairEnvelope.pair_envelope;[exact (seed G P tl s B)|exact F].
Defined.
Definition combine G P a F u q qs s e h tl (M:derives G (models P))
 (D:derives G (Le (pair_term h tl) (old_bound P))) (Q:derives G (Le (pair_term q qs) (pool P)))
 (Head:derives G (old P Tree [a;F;u;q;s])) (Tail:derives G (new P Children [a;F;u;qs;e])) (Fit:derives G (fits P tl e)):
 derives G (rebuilt P a F u (pair_term q qs) (pair_term h tl)).
Proof.
 pose (fit:=cons_fit G P h tl s e ltac:(eapply transitive;[exact (old_field _ _ _ _ 4 Head)|component M]) Fit).
 eapply save;[exact D|exact fit|apply write_cons;[exact M| |exact (copy _ _ _ _ M Head)|exact Tail]].
 apply price;[exact M|cbn;lia|].
 repeat split;first [exact tt|exact (destination _ _ _ _ D fit)|apply field;exact Q|
 apply field;eapply transitive;[first [exact (old_field _ _ _ _ 0 Head)|exact (old_field _ _ _ _ 1 Head)|exact (old_field _ _ _ _ 2 Head)]|component M]].
Defined.
Definition point P a F xs u c d qs:=Imp (old P Children [a;cell F xs;varcode c;qs;d]) (rebuilt P a F u qs d).
Definition level P a F xs u c d:=BAll (old_bound P) (point (map_terms sh P) (sh a) (sh F) (sh xs) (sh u) (sh c) (sh d) (Var 0)).
Definition prop P a F xs u c:=level (map_terms sh P) (sh a) (sh F) (sh xs) (sh u) (sh c) (Var 0).
Definition prior P a F xs u c d:=ArithmeticInductionSyntax.before (prop P a F xs u c) d.
Lemma point_ren P a F xs u c d qs f:rename_formula f (point P a F xs u c d qs)=
 point (map_terms (rn f) P) (rn f a) (rn f F) (rn f xs) (rn f u) (rn f c) (rn f d) (rn f qs).
Proof. unfold point,old;cbn [rename_formula];rewrite rebuilt_ren,fact_rename;cbn [map];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma point_sub P a F xs u c d qs f:subst_formula f (point P a F xs u c d qs)=
 point (map_terms (subst_term f) P) (subst_term f a) (subst_term f F) (subst_term f xs) (subst_term f u) (subst_term f c) (subst_term f d) (subst_term f qs).
Proof. unfold point,old;cbn [subst_formula];rewrite rebuilt_sub,fact_subst;cbn [map];unfold binary,unary,atom;rewrite !ArithmeticCallSyntax.pair_subst,!ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma shifted_map P f:map_terms (rn (lift_rename f)) (map_terms sh P)=map_terms sh (map_terms (rn f) P).
Proof. destruct P;unfold map_terms;projections;now rewrite !ArithmeticFormulaActions.rename_shift. Qed.
Lemma substituted_map P f:map_terms (subst_term (lift_subst f)) (map_terms sh P)=map_terms sh (map_terms (subst_term f) P).
Proof. destruct P;unfold map_terms;projections;now rewrite !ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma level_ren P a F xs u c d f:rename_formula f (level P a F xs u c d)=level (map_terms (rn f) P) (rn f a) (rn f F) (rn f xs) (rn f u) (rn f c) (rn f d).
Proof. unfold level,BAll;cbn [rename_formula];rewrite point_ren,shifted_map,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma level_sub P a F xs u c d f:subst_formula f (level P a F xs u c d)=level (map_terms (subst_term f) P) (subst_term f a) (subst_term f F) (subst_term f xs) (subst_term f u) (subst_term f c) (subst_term f d).
Proof. unfold level,BAll;cbn [subst_formula];rewrite point_sub,substituted_map,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma prop_ren P a F xs u c f:rename_formula (lift_rename f) (prop P a F xs u c)=prop (map_terms (rn f) P) (rn f a) (rn f F) (rn f xs) (rn f u) (rn f c).
Proof. unfold prop;rewrite level_ren,shifted_map,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren P a F xs u c d f:rename_formula f (prior P a F xs u c d)=prior (map_terms (rn f) P) (rn f a) (rn f F) (rn f xs) (rn f u) (rn f c) (rn f d).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma inst_prop P a F xs u c d:inst d (prop P a F xs u c)=level P a F xs u c d.
Proof. unfold inst,prop;rewrite level_sub,map_sh,!instantiate_shift_term;reflexivity. Qed.
Definition use_level G P a F xs u c d qs (H:derives G (level P a F xs u c d)) (O:derives G (old P Children [a;cell F xs;varcode c;qs;d])):
 derives G (rebuilt P a F u qs d).
Proof. pose proof (all_elim _ _ qs H) as T;unfold inst in T;cbn [subst_formula] in T;rewrite point_sub,map_sh,!instantiate_shift_term in T.
 exact (imp_elim _ _ _ (imp_elim _ _ _ T (old_field _ _ _ _ 3 O)) O). Defined.

Definition same_result G P a F u b b' d d' (B:derives G (Eq b b')) (D:derives G (Eq d d'))
 (H:derives G (rebuilt P a F u b d)):derives G (rebuilt P a F u b' d').
Proof.
 pose proof (eq_subst G b b' (rebuilt (map_terms sh P) (sh a) (sh F) (sh u) (Var 0) (sh d))) as X.
 pose proof (eq_subst G d d' (rebuilt (map_terms sh P) (sh a) (sh F) (sh u) (sh b') (Var 0))) as Y.
 unfold inst in X,Y;rewrite !rebuilt_sub,!map_sh,!instantiate_shift_term in X,Y;exact (Y D (X B H)).
Defined.
Definition pair_step G P a F xs u c ds q qs h tl (M:derives G (models P)) (N:derives G (rawf P Natural [c;Zero]))
 (Bank:derives G (old P Children [a;F;u;xs;ds])) (I:derives G (prior P a F xs u c (pair_term h tl)))
 (D:derives G (Le (pair_term h tl) (old_bound P))) (Q:derives G (Le (pair_term q qs) (pool P)))
 (Hd:derives G (old P Tree [a;cell F xs;varcode c;q;h])) (Tl:derives G (old P Children [a;cell F xs;varcode c;qs;tl])):
 derives G (rebuilt P a F u (pair_term q qs) (pair_term h tl)).
Proof.
 pose proof (ArithmeticPrefixRules.use_row G _ _ tl I (ArithmeticPairDeductions.right_bound _ _ _)) as U;rewrite inst_prop in U.
 pose (T:=use_level _ _ _ _ _ _ _ _ _ U Tl).
 pose (S0:=VariableCut.variable_cut _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(component M) ltac:(component M) N Hd Bank).
 eapply open_list;[exact T|];intros J f e mv fit tail;rewrite rebuilt_ren,!ArithmeticCallSyntax.pair_rename.
 pose proof (mv _ S0) as S';rewrite found_rename in S'.
 pose (P':=map_terms (rn f) P).
 assert (m:derives J (models P')) by (shifted mv M).
 assert (bound:derives J (Le (pair_term (rn f h) (rn f tl)) (old_bound P'))) by (shifted mv D).
 assert (dom:derives J (Le (pair_term (rn f q) (rn f qs)) (pool P'))) by (shifted mv Q).
 eapply (use_found J P');[exact S'|];intros K g s push head;rewrite rebuilt_ren,!ArithmeticCallSyntax.pair_rename.
 eapply (combine K (map_terms (rn g) P'));[shifted push m|shifted push bound|shifted push dom|exact head|
 shifted push tail|pose proof (push _ fit) as z;rewrite fits_ren in z;exact z].
Defined.
Definition empty_bank G P a F xs u ds (M:derives G (models P)) (Bank:derives G (old P Children [a;F;u;xs;ds]))
 (N:derives G (Le (atom GEmpty) (old_bound P))):derives G (rebuilt P a F u (atom GEmpty) (atom GEmpty)).
Proof.
 assert (E:derives G (Le (atom GEmpty) (pool P))) by (eapply transitive;[exact N|component M]).
 eapply save;[exact N|apply seed,E|apply write_nil;[exact M|]].
 apply price;[exact M|cbn;lia|];repeat split;first [exact tt|apply field;exact E|apply field;eapply transitive;
 [first [exact (old_field _ _ _ _ 0 Bank)|exact (old_field _ _ _ _ 1 Bank)|exact (old_field _ _ _ _ 2 Bank)]|component M]].
Defined.

Definition at_list G P a F xs u c ds d qs (M:derives G (models P)) (N:derives G (rawf P Natural [c;Zero]))
 (Bank:derives G (old P Children [a;F;u;xs;ds])) (I:derives G (prior P a F xs u c d))
 (O:derives G (old P Children [a;cell F xs;varcode c;qs;d])):derives G (rebuilt P a F u qs d).
Proof.
 pose (BD:=old_field _ _ _ _ 4 O);pose (BQ:=old_field _ _ _ _ 3 O).
 eapply (cases_for _ _ args_group);[component M|exact O|];cbn [args branches];split;[|split;[|exact tt]];unfold branch,ArithmeticQuantifierBlocks.raise;rewrite rebuilt_ren.
 all:match goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?g) _=>
   pose (lift:=enter g n v mat);pose proof (lift _ M) as m;rewrite models_ren in m;
   pose (p:=map_terms (ArithmeticClauseFormula.up n) P);pose (f:=ArithmeticClauseFormula.up n);
   assert (bank:derives _ (old p Children [f a;f F;f u;f xs;f ds])) by (shifted lift Bank);
   assert (bd:derives _ (Le (f d) (old_bound p))) by (shifted lift BD) end.
 - eapply (same_result _ _ _ _ _ (atom GEmpty) _ (atom GEmpty));[read_field 3|read_field 4|].
   eapply empty_bank;[exact m|exact bank|eapply left_equality;[apply symmetry;read_field 4|exact bd]].
 - eapply (same_result _ _ _ _ _ (pair_term (Var 3) (Var 4)) _ (pair_term (Var 5) (Var 6)));[read_field 3|read_field 4|].
   eapply (pair_step _ p _ _ _ _ (f c));[exact m|shifted lift N|exact bank| | | | |].
   + pose proof (lift _ I) as past;rewrite prior_ren in past.
     eapply ArithmeticPrefixRules.restrict;[exact past|eapply right_equality;[read_field 4|apply reflexive]].
   + eapply left_equality;[apply symmetry;read_field 4|exact bd].
   + eapply transitive;[eapply left_equality;[apply symmetry;read_field 3|shifted lift BQ]|component m].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;Var 3;Var 5]).
     * repeat split;first [apply eq_reflexivity|read_field 0|read_field 1|read_field 2|exact tt].
     * eapply (recursive_premise _ args_cons (raw_table P) (Succ (raw_bound P)) (old_table P) (Succ (old_bound P)) (invoke Children [a;cell F xs;varcode c;qs;d]) 0 Tree [Var 0;Var 1;Var 2;Var 3;Var 5]);[cbn;lia|reflexivity|apply here].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;Var 4;Var 6]).
     * repeat split;first [apply eq_reflexivity|read_field 0|read_field 1|read_field 2|exact tt].
     * eapply (recursive_premise _ args_cons (raw_table P) (Succ (raw_bound P)) (old_table P) (Succ (old_bound P)) (invoke Children [a;cell F xs;varcode c;qs;d]) 1 Children [Var 0;Var 1;Var 2;Var 4;Var 6]);[cbn;lia|reflexivity|apply here].
Qed.

Theorem graft G P a F xs u c ds qs d (M:derives G (models P)) (N:derives G (rawf P Natural [c;Zero]))
 (Bank:derives G (old P Children [a;F;u;xs;ds])) (O:derives G (old P Children [a;cell F xs;varcode c;qs;d])):
 derives G (rebuilt P a F u qs d).
Proof.
 assert (AllLists:derives G (All (prop P a F xs u c))).
 { apply ArithmeticStrongInduction.course_of_values.
   - apply bounded_all,bounded_imp;[apply fact_bounded|apply bounded_ex,bounded_and;[constructor|apply fact_bounded]].
   - pose proof (renaming _ _ S M) as m;rewrite models_ren in m.
     pose proof (renaming _ _ S N) as n;unfold rawf in n;rewrite fact_rename in n.
     pose proof (renaming _ _ S Bank) as bank;unfold old in bank;rewrite fact_rename in bank.
     apply all_intro,imp_intro.
     match goal with |-derives (?h::?J) _=>assert (past:derives (h::J) (prior (map_terms (rn S) P) (rn S a) (rn S F)
       (rn S xs) (rn S u) (rn S c) (Var 0))) by (unfold prior;rewrite <-prop_ren;apply here) end.
     pose proof (renaming _ _ S past) as past';rewrite prior_ren in past'.
     pose proof (renaming _ _ S m) as m';rewrite models_ren in m'.
     pose proof (renaming _ _ S n) as n';rewrite fact_rename in n'.
     pose proof (renaming _ _ S bank) as bank';rewrite fact_rename in bank'.
     unfold prop,level;apply all_intro,imp_intro,imp_intro.
     eapply at_list;[do 2 apply under;eapply weaken;[|exact m']|do 2 apply under;eapply weaken;[|exact n']|
       do 2 apply under;eapply weaken;[|exact bank']|do 2 apply under;exact past'|apply here];
       intros X incl;cbn [map In] in *;right;exact incl. }
 pose proof (all_elim _ _ d AllLists) as B;rewrite inst_prop in B;exact (use_level _ _ _ _ _ _ _ _ _ B O).
Qed.
Theorem substitute G P a F xs u c ds qs d y (M:derives G (models P)) (N:derives G (rawf P Natural [c;Zero]))
 (Bank:derives G (old P Children [a;F;u;xs;ds])) (O:derives G (old P Children [a;cell F xs;varcode c;qs;d]))
 (S0:derives G (rawf P Substitute [Zero;u;varcode c;y])):derives G (rebuilt P a F y qs d).
Proof.
 pose (Y:=ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ ltac:(component M) N S0).
 pose proof (eq_subst G u y (rebuilt (map_terms sh P) (sh a) (sh F) (Var 0) (sh qs) (sh d))) as K.
 unfold inst in K;rewrite !rebuilt_sub,!map_sh,!instantiate_shift_term in K;apply K;[apply symmetry,Y|eapply graft;eassumption].
Qed.
Definition parameters:=Tables (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9).
Definition sentence:=Nat.iter 16 All
 (Imp (models parameters) (Imp (rawf parameters Natural [Var 4;Zero])
 (Imp (old parameters Children [Var 8;Var 7;Var 5;Var 6;Var 3])
 (Imp (old parameters Children [Var 8;cell (Var 7) (Var 6);varcode (Var 4);Var 2;Var 1])
 (Imp (rawf parameters Substitute [Zero;Var 5;varcode (Var 4);Var 0])
 (rebuilt parameters (Var 8) (Var 7) (Var 0) (Var 2) (Var 1))))))).
Theorem universal:derives [] sentence.
Proof. do 16 apply all_intro;do 5 apply imp_intro;eapply substitute;[do 4 apply under;apply here|do 3 apply under;apply here|
 do 2 apply under;apply here|apply under,here|apply here]. Qed.
Print Assumptions graft.
Print Assumptions universal.
