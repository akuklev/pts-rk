(** A bounded walk down actual Substitute rows. A ledger digit contains only the current source subterm and environment. The walk discovers the lifted compound operand and the contractum itself. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticEquality ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticFactTransport ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticSubstitutionVariableValues ArithmeticUniversalBlocks ArithmeticQuantifierBlocks ArithmeticLogicalDeductions
 ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticWitnessAssignments
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticDiscreteOrder.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
From ObserverSubstitution Require Import VariableWitness PathSyntax BinderWalk PullShift PullInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedDigits.ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Local Abbreviation rn:=rename_term.
Local Abbreviation sub:=subst_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation varcode:=(unary TVar).
Local Abbreviation cell:=(binary GExtend).


Definition models P:=And (model (raw P) (original P) (Succ (raw P)))
 (ObservationProgram.model (radius P) (original P) (Succ (raw P)) (observer P)).
Lemma models_ren P f:rename_formula f (models P)=models (act (rn f) P).
Proof. unfold models;cbn [rename_formula];rewrite model_rename,ArgumentSelection.model_rename;reflexivity. Qed.
Definition obs tag P E u d:=fact (observer P) (Succ (radius P)) (op tag) [label P;E;u;demand P;d].
Definition cut P i v t y:=fact (original P) (Succ (raw P)) Substitute [i;v;t;y].
Definition point tag P E0 u d i t E v y:=And (at_digit P i t E)
 (And (cut P i v t y) (Imp (obs tag P E v d) (obs tag P E0 u d))).
Definition live tag P E0 u d i:=exists_block 4 (raw P)
 (point tag (act (up 4) P) (up 4 E0) (up 4 u) (up 4 d) (up 4 i) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_ren tag P E0 u d i t E v y f:rename_formula f (point tag P E0 u d i t E v y)=
 point tag (act (rn f) P) (rn f E0) (rn f u) (rn f d) (rn f i) (rn f t) (rn f E) (rn f v) (rn f y).
Proof. unfold point,cut,obs;cbn [rename_formula];rewrite at_ren,!fact_rename;reflexivity. Qed.
Lemma point_sub tag P E0 u d i t E v y f:subst_formula f (point tag P E0 u d i t E v y)=
 point tag (act (sub f) P) (sub f E0) (sub f u) (sub f d) (sub f i) (sub f t) (sub f E) (sub f v) (sub f y).
Proof. unfold point,cut,obs;cbn [subst_formula];rewrite at_sub,!fact_subst;reflexivity. Qed.
Lemma live_ren tag P E0 u d i f:rename_formula f (live tag P E0 u d i)=live tag (act (rn f) P) (rn f E0) (rn f u) (rn f d) (rn f i).
Proof. unfold live;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,up_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma live_sub tag P E0 u d i f:subst_formula f (live tag P E0 u d i)=live tag (act (sub f) P) (sub f E0) (sub f u) (sub f d) (sub f i).
Proof. unfold live;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,up_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma small tag P E0 u d i:bounded (live tag P E0 u d i).
Proof. apply exists_bounded,bounded_and;[apply digit_bounded|apply bounded_and;[apply fact_bounded|apply bounded_imp;apply fact_bounded]]. Qed.
Lemma save G tag P E0 u d i t E v y (fit:derives G (Le E (raw P))) (D:derives G (point tag P E0 u d i t E v y)):
 derives G (live tag P E0 u d i).
Proof. pose (C:=and_left _ _ _ (and_right _ _ _ D)).
 unfold live;apply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun n=>nth n [y;v;E;t] Zero)).
 - intros [|[|[|[|n]]]] l;try lia;cbn [nth];first [exact fit|apply ArithmeticDiscreteOrder.reflects;
   first [exact (field_bound _ _ _ _ [i;v;t;y] 1 C)|exact (field_bound _ _ _ _ [i;v;t;y] 2 C)|exact (field_bound _ _ _ _ [i;v;t;y] 3 C)]].
 - rewrite point_sub,up_assign,!ArithmeticLocalAssignments.assign_up;exact D.
Qed.
Lemma open_live G tag P E0 u d i goal (L:derives G (live tag P E0 u d i))
 (use:forall J f t E v y,extension G J f->derives J (point tag (act (rn f) P) (rn f E0) (rn f u) (rn f d) (rn f i) t E v y)->
 derives J (rename_formula f goal)):derives G goal.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact L].
 eapply (use _ _ (Var 3) (Var 2) (Var 1) (Var 0));[apply enter|apply here]. Qed.
Local Ltac carry mv h:=let z:=fresh in pose proof (mv _ h) as z;
 rewrite ?models_ren,?point_ren,?edge_ren,?at_ren,?edge_data_ren in z;unfold obs,cut in z;
 cbn [rename_formula rename_term] in z;rewrite ?fact_rename in z;cbn [map rename_term] in z;
 rewrite ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename in z;exact z.
Lemma change G tag P E F u v d (e:derives G (Eq E F)) (t:derives G (Eq u v)) (H:derives G (obs tag P E u d)):
 derives G (obs tag P F v d).
Proof. eapply (ArithmeticFactTransport.transport _ _ _ _ [label P;E;u;demand P;d]);[repeat split;first [exact e|exact t|apply eq_reflexivity|exact tt]|exact H]. Qed.
Lemma cross G tag P E0 u d i t F v y A b E xs (M:derives G (models P))
 (L:derives G (point tag P E0 u d i t F v y)) (D:derives G (edge_data P i A b E xs)):
 derives G (live tag P E0 u d (Succ i)).
Proof.
 destruct (digit_agreement _ _ _ _ _ _ _ (and_left _ _ _ L) (and_left _ _ _ D)) as [shape env].
 pose (prev:=and_right _ _ _ (and_right _ _ _ L)).
 pose (route:=and_left _ _ _ (and_right _ _ _ D)). pose (fit:=and_right _ _ _ (and_right _ _ _ D)).
 assert (c:derives G (cut P i v (binary TLam A b) y)).
 { eapply (ArithmeticFactTransport.transport _ _ _ _ [i;v;t;y]);[repeat split;first [exact shape|apply eq_reflexivity|exact tt]|eapply and_left,and_right;exact L]. }
 eapply BinderWalk.binder;[exact (and_left _ _ _ M)|exact c|].
 intros J f z w mv shift next;rewrite live_ren. pose (P':=act (rn f) P).
 assert (m:derives J (models P')) by (carry mv M).
 apply (save J tag P' (rn f E0) (rn f u) (rn f d) (Succ (rn f i)) (rn f b) (cell (rn f E) (rn f xs)) w z);[carry mv fit|].
 apply and_intro;[carry mv route|apply and_intro;[exact next|apply imp_intro]].
 eapply imp_elim;[apply under;carry mv prev|].
 eapply (change _ tag P' (rn f E) (rn f F) (rn f v) (rn f v) (rn f d));[apply symmetry,under;exact (mv _ env)|apply eq_reflexivity|].
 eapply PullShift.same_table;[apply under;exact (and_left _ _ _ m)|apply under;exact (and_right _ _ _ m)|apply under;exact shift|apply here].
Qed.
Lemma step G tag P E0 u d i (M:derives G (models P)) (L:derives G (live tag P E0 u d i)) (D:derives G (edge P i)):
 derives G (live tag P E0 u d (Succ i)).
Proof. eapply open_live;[exact L|];intros J f t F v y mv p;rewrite live_ren.
 assert (m:derives J (models (act (rn f) P))) by (carry mv M).
 eapply PathSyntax.use_edge;[carry mv D|];intros K g A b E xs lift ed;rewrite live_ren.
 eapply cross;[carry lift m|carry lift p|exact ed].
Qed.
Definition invariant tag P E0 u d n:=Imp (Le (Var 0) (sh n)) (live tag (act sh P) (sh E0) (sh u) (sh d) (Var 0)).
Theorem walk G tag P E0 u d n (M:derives G (models P)) (Z:derives G (live tag P E0 u d Zero)) (H:derives G (history P n)):
 derives G (live tag P E0 u d n).
Proof.
 pose proof (ArithmeticDomainDeductions.fresh_all G _ H) as edges.
 assert (all:derives G (All (invariant tag P E0 u d n))).
 { apply ArithmeticOrderDeductions.induct.
   - apply bounded_imp;[constructor|apply small].
   - unfold invariant,inst;cbn [subst_formula];rewrite live_sub,setup_inst,!instantiate_shift_term;apply imp_intro,under,Z.
   - pose proof (renaming _ _ S M) as m;rewrite models_ren in m.
     apply all_intro,imp_intro;unfold invariant;cbn [subst_formula];rewrite live_sub,setup_next.
     cbn [subst_term next_subst];rewrite !ArithmeticOrderDeductions.next_shift.
     apply imp_intro;match goal with |- derives ?J _=>assert (lt:derives J (Le (Var 0) (sh n))) by
        (eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticOrderDeductions.successor_right,ArithmeticOrderDeductions.reflexive|apply here]) end.
     apply step;[do 2 apply under;exact m|eapply imp_elim;[apply under,here|exact lt]|].
     eapply imp_elim;[eapply imp_elim;[do 2 apply under;exact edges|exact lt]|apply here]. }
 pose proof (all_elim _ _ n all) as at_n;unfold inst,invariant in at_n;cbn [subst_formula] in at_n;
 rewrite live_sub,setup_inst,!instantiate_shift_term in at_n;exact (imp_elim _ _ _ at_n (ArithmeticOrderDeductions.reflexive G n)).
Qed.
Print Assumptions walk.

Definition data tag P n b F E0 u d v y:=And (cut P n v (varcode b) y)
 (And (Eq y v) (Imp (obs tag P F y d) (obs tag P E0 u d))).
Definition answer tag P n b F E0 u d:=exists_block 2 (raw P)
 (data tag (act (up 2) P) (up 2 n) (up 2 b) (up 2 F) (up 2 E0) (up 2 u) (up 2 d) (Var 1) (Var 0)).
Lemma data_sub tag P n b F E0 u d v y f:subst_formula f (data tag P n b F E0 u d v y)=
 data tag (act (sub f) P) (sub f n) (sub f b) (sub f F) (sub f E0) (sub f u) (sub f d) (sub f v) (sub f y).
Proof. unfold data,cut,obs;cbn [subst_formula];rewrite !fact_subst;cbn [map];unfold unary,atom;
 rewrite ArithmeticCallSyntax.pair_subst,ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma answer_ren tag P n b F E0 u d f:rename_formula f (answer tag P n b F E0 u d)=
 answer tag (act (rn f) P) (rn f n) (rn f b) (rn f F) (rn f E0) (rn f u) (rn f d).
Proof. unfold answer;rewrite ArithmeticBoundedClauseSyntax.block_rename;unfold data,cut,obs;cbn [rename_formula];
 rewrite !fact_rename;cbn [map];rewrite ArithmeticArgumentPruning.unary_rename,!ArithmeticBoundedClauseSyntax.up_rename;
 unfold act;cbn [PathSyntax.raw PathSyntax.original PathSyntax.radius PathSyntax.observer PathSyntax.label PathSyntax.demand rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma finish G tag P n b F E0 u d t E v y (M:derives G (models P))
 (leaf:derives G (at_digit P n (varcode b) F)) (num:derives G (fact (original P) (Succ (raw P)) Natural [b;n]))
 (pt:derives G (point tag P E0 u d n t E v y)):derives G (answer tag P n b F E0 u d).
Proof.
 destruct (digit_agreement _ _ _ _ _ _ _ (and_left _ _ _ pt) leaf) as [shape env].
 assert (row:derives G (cut P n v (varcode b) y)).
 { eapply (ArithmeticFactTransport.transport _ _ _ _ [n;v;t;y]);[repeat split;first [exact shape|apply eq_reflexivity|exact tt]|eapply and_left,and_right;exact pt]. }
 pose (selected:=ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ (and_left _ _ _ M) num row).
 unfold answer;apply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with O=>y|_=>v end)).
 - intros [|i] h;apply ArithmeticDiscreteOrder.reflects;first [exact (field_bound _ _ _ _ [n;v;varcode b;y] 3 row)|exact (field_bound _ _ _ _ [n;v;varcode b;y] 1 row)].
 - rewrite data_sub,up_assign,!ArithmeticLocalAssignments.assign_up.
   apply and_intro;[exact row|apply and_intro;[exact selected|apply imp_intro]].
   eapply imp_elim;[apply under;exact (and_right _ _ _ (and_right _ _ _ pt))|].
   eapply (change _ tag P F E y v d);[apply under,symmetry;exact env|apply under;exact selected|apply here].
Qed.
Theorem selected G tag P n b F E0 u d t y (M:derives G (models P)) (H:derives G (history P n))
 (start:derives G (at_digit P Zero t E0)) (fit:derives G (Le E0 (raw P))) (root:derives G (cut P Zero u t y))
 (leaf:derives G (at_digit P n (varcode b) F)) (num:derives G (fact (original P) (Succ (raw P)) Natural [b;n])):
 derives G (answer tag P n b F E0 u d).
Proof.
 assert (base:derives G (live tag P E0 u d Zero)).
 { eapply save;[exact fit|apply and_intro;[exact start|apply and_intro;[exact root|apply imp_intro,here]]]. }
 eapply open_live;[exact (walk G tag P E0 u d n M base H)|].
 intros J f term env arg output mv pt;rewrite answer_ren;eapply finish;[carry mv M|carry mv leaf|carry mv num|exact pt].
Qed.
Definition sentence tag:=let P:=Setup (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) Zero in
 let n:=Var 7 in let E:=Var 6 in let u:=Var 5 in let d:=Var 4 in let t:=Var 3 in let y:=Var 2 in let b:=Var 1 in let F:=Var 0 in
 Nat.iter 16 All (Imp (models P) (Imp (history P n) (Imp (at_digit P Zero t E) (Imp (Le E (raw P)) (Imp (cut P Zero u t y)
 (Imp (at_digit P n (varcode b) F) (Imp (fact (original P) (Succ (raw P)) Natural [b;n]) (answer tag P n b F E u d)))))))).
Theorem universal tag:derives [] (sentence tag).
Proof. do 16 apply all_intro;do 7 apply imp_intro;eapply selected;
 [do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Print Assumptions selected.
Print Assumptions universal.
