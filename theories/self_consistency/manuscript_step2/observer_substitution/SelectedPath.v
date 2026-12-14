(** A closed EA deduction for substitution of a variable argument at an
    arbitrary object depth. Both the lifted numeral and the output term
    are bounded witnesses. The path ledger consists entirely of input data. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticArgumentPruning ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticCallSyntax
 ArithmeticDomainDeductions ArithmeticSubstitutionVariableValues ArithmeticHereditaryFacts.
From PTSrk.FiniteObservations Require Import ObservationProgram VariableCut ArgumentSelection LookupAgreement.
From ObserverSubstitution Require Import VariableWitness PathSyntax BinderWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation varcode:=(unary TVar).
Local Abbreviation cv:=(atom CVar).
Local Abbreviation up:=ArithmeticClauseFormula.up.

Definition answer_data P n F b c y :=
 And (fact (original P) (Succ (raw P)) Natural [c;Add (base_index P) n])
 (And (fact (original P) (Succ (raw P)) Substitute [n;varcode c;varcode b;y])
 (And (Eq y (varcode c)) (observes (radius P) (observer P) (label P) F y (demand P) cv))).
Definition answer P n F b := exists_block 2 (raw P)
  (answer_data (act (up 2) P) (up 2 n) (up 2 F) (up 2 b) (Var 1) (Var 0)).
Lemma answer_data_sub P n F b c y f :
 subst_formula f (answer_data P n F b c y)=answer_data (act (subst_term f) P)
 (subst_term f n) (subst_term f F) (subst_term f b) (subst_term f c) (subst_term f y).
Proof. unfold answer_data,observes;cbn [subst_formula];rewrite !fact_subst;cbn [map subst_term];
 unfold unary,atom;rewrite !ArithmeticCallSyntax.pair_subst,!ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma answer_data_ren P n F b c y f :
 rename_formula f (answer_data P n F b c y)=answer_data (act (rn f) P)
 (rn f n) (rn f F) (rn f b) (rn f c) (rn f y).
Proof. unfold answer_data,observes;cbn [rename_formula];rewrite !fact_rename;
 cbn [map rename_term];rewrite !ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma answer_ren P n F b f :
 rename_formula f (answer P n F b)=answer (act (rn f) P) (rn f n) (rn f F) (rn f b).
Proof. unfold answer;rewrite ArithmeticBoundedClauseSyntax.block_rename,answer_data_ren,
 up_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.

Definition terminal G P n F b t E c j y (C:derives G (settings P))
 (L:derives G (state P n t E c j y)) (D:derives G (at_digit P n (varcode b) F))
 (N:derives G (fact (original P) (Succ (raw P)) Natural [b;n])) (Fit:derives G (Le F (raw P))) :
 derives G (answer P n F b).
Proof.
 destruct (digit_agreement _ _ _ _ _ _ _ (and_left _ _ _ L) D) as [term_eq env_eq].
 assert (row:derives G (fact (original P) (Succ (raw P)) Substitute [n;varcode c;varcode b;y])).
 { eapply (ArithmeticFactTransport.transport _ _ _ _ [n;varcode c;t;y]);[|part L].
   repeat split;first [exact term_eq|apply eq_reflexivity|exact tt]. }
 pose (Y:=ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ ltac:(part C) N row).
 assert (obs:derives G (observes (radius P) (observer P) (label P) F y (demand P) cv)).
 { apply (change_subject _ _ _ _ _ _ _ _ _ (symmetry _ _ _ Y)).
   eapply (write_variable _ _ (original P) (Succ (raw P)) _ _ _ _ j);[part C|part L| |].
   - eapply (ArithmeticFactTransport.transport _ _ _ _ [E;j;demand P]);[|part L].
     repeat split;first [exact env_eq|apply eq_reflexivity|exact tt].
   - eapply tree_price;[part C|part C|exact Fit|apply ArithmeticDiscreteOrder.reflects;
       exact (field_bound _ _ _ Substitute [n;varcode c;varcode b;y] 1 row)|part C]. }
 unfold answer;apply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>nth i [y;c] Zero)).
 - intros [|[|k]] I;try lia;cbn [nth];apply ArithmeticDiscreteOrder.reflects;
     [exact (field_bound _ _ _ Substitute [n;varcode c;varcode b;y] 3 row)|
      exact (field_bound _ _ _ Natural [c;j] 0 ltac:(part L))].
 - rewrite answer_data_sub,up_assign,!ArithmeticLocalAssignments.assign_up;unfold answer_data.
   apply and_intro;[|apply and_intro;[exact row|apply and_intro;assumption]].
   eapply (ArithmeticFactTransport.transport _ _ _ _ [c;j]);[|part L].
   split;[apply eq_reflexivity|split;[part L|exact tt]].
Defined.

Definition bank_lookup G P E c xs ds (C:derives G (settings P))
 (N:derives G (fact (original P) (Succ (raw P)) Natural [c;base_index P]))
 (Member:derives G (fact (observer P) (Succ (radius P)) Maximum [xs;demand P]))
 (Bank:derives G (fact (observer P) (Succ (radius P)) Children [label P;E;varcode c;xs;ds])) :
 derives G (fact (observer P) (Succ (radius P)) Lookup [E;base_index P;demand P]).
Proof.
 pose proof (ArgumentSelection.select_argument _ _ _ _ _ _ _ _ _ _ _ ltac:(part C) Member Bank) as O.
 eapply ex_elim;[exact O|];unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 eapply VariableCut.read_variable with (j:=shift_term c) (d:=Var 0).
 - apply under;pose proof (renaming _ _ S C) as H;rewrite settings_ren in H;part H.
 - apply under;pose proof (renaming _ _ S C) as H;rewrite settings_ren in H;part H.
 - apply under;pose proof (renaming _ _ S N) as H;rewrite fact_rename in H;exact H.
 - eapply and_right,here.
Defined.

Definition source_member G P L T old b n d xs (C:derives G (settings P))
 (Reader:derives G (ArithmeticHereditaryFacts.model L (original P) (Succ (raw P)) T (Succ L)))
 (Read:derives G (fact T (Succ L) Positive [old;n;xs]))
 (N:derives G (fact (original P) (Succ (raw P)) Natural [b;n]))
 (Body:derives G (observes (radius P) (observer P) (label P) old (varcode b) (demand P) d)) :
 derives G (fact (observer P) (Succ (radius P)) Maximum [xs;demand P]).
Proof.
 pose (look:=VariableCut.read_variable _ _ _ _ _ _ _ _ _ _ _ ltac:(part C) ltac:(part C) N Body).
 pose (A:=LookupAgreement.lookup_agreement _ _ _ _ _ _ _ _ _ _ (demand P) Reader ltac:(part C) Read).
 exact (forward _ _ _ (imp_elim _ _ _ A (ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ look))) look).
Defined.

Definition inputs P n t E c y b F xs ds L T old db :=
 And (settings P) (And (history P n) (And (at_digit P Zero t E)
 (And (Le E (raw P)) (And (at_digit P n (varcode b) F) (And (Le F (raw P))
 (And (fact (original P) (Succ (raw P)) Natural [c;base_index P])
 (And (fact (original P) (Succ (raw P)) Substitute [Zero;varcode c;t;y])
 (And (fact (original P) (Succ (raw P)) Natural [b;n])
 (And (fact (observer P) (Succ (radius P)) Children [label P;E;varcode c;xs;ds])
 (And (ArithmeticHereditaryFacts.model L (original P) (Succ (raw P)) T (Succ L))
 (And (fact T (Succ L) Positive [old;n;xs])
 (observes (radius P) (observer P) (label P) old (varcode b) (demand P) db)))))))))))).

Theorem return_selected G P n t E c y b F xs ds L T old db
 (I:derives G (inputs P n t E c y b F xs ds L T old db)) : derives G (answer P n F b).
Proof.
 unfold inputs in I.
 pose (member:=source_member G P L T old b n db xs ltac:(part I) ltac:(part I)
   ltac:(part I) ltac:(part I) ltac:(part I)).
 pose (look:=bank_lookup G P E c xs ds ltac:(part I) ltac:(part I) member ltac:(part I)).
 assert (Z:derives G (live P Zero)).
 { apply (save G P Zero t E c (base_index P) y);[part I|unfold state].
   apply and_intro;[part I|apply and_intro;[part I|apply and_intro;[part I|apply and_intro;[exact look|apply symmetry,arithmetic,addition_zero]]]]. }
 pose (H:=walk G P n ltac:(part I) Z ltac:(part I)).
 pose proof (ltac:(part I):derives G (settings P)) as C.
 pose proof (ltac:(part I):derives G (at_digit P n (varcode b) F)) as D.
 pose proof (ltac:(part I):derives G (fact (original P) (Succ (raw P)) Natural [b;n])) as N.
 pose proof (ltac:(part I):derives G (Le F (raw P))) as fit.
 eapply use_live;[exact H|];intros J f s E' z j v mv st;rewrite answer_ren.
 eapply terminal;[carry mv C|exact st|carry mv D|carry mv N|carry mv fit].
Qed.

Definition parameters:=Setup (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16)
 (Var 15) (Var 14) (Var 13).
Definition sentence:=Nat.iter 22 All
 (Imp (inputs parameters (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6)
                         (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))
      (answer parameters (Var 12) (Var 6) (Var 7))).
Theorem universal : derives [] sentence.
Proof. do 22 apply all_intro;apply imp_intro;eapply return_selected,here. Qed.
Print Assumptions return_selected.
Print Assumptions universal.
