(** An input-only ledger. Each digit is (source subterm, destination
    observation environment). No lifted argument, output term, observation
    proof, substitution row, or variable index occurs in a ledger digit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticEquality ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticUniversalBlocks ArithmeticQuantifierBlocks ArithmeticLogicalDeductions
 ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticWitnessAssignments
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticDiscreteOrder.
From PTSrk.FiniteObservations Require Import ObservationProgram.
From ObserverSubstitution Require Import VariableWitness.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedDigits.ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Local Abbreviation rn:=rename_term.
Local Abbreviation sub:=subst_term.
Local Abbreviation varcode:=(unary TVar).
Local Abbreviation cell:=(binary GExtend).

Record setup := Setup { raw:term; original:term; radius:term; observer:term;
                       label:term; demand:term; ledger:term; width:term; base_index:term }.
Definition act (f:term->term) P:=Setup (f (raw P)) (f (original P)) (f (radius P)) (f (observer P))
  (f (label P)) (f (demand P)) (f (ledger P)) (f (width P)) (f (base_index P)).
Local Abbreviation upr k := (act (up k)).
Definition at_digit P i t E:=digitF (ledger P) (width P) i (pair_term t E).
Definition edge_data P i A b E xs:=And (at_digit P i (binary TLam A b) E)
  (And (at_digit P (Succ i) b (cell E xs)) (Le (cell E xs) (raw P))).
Definition edge P i:=exists_block 4 (raw P)
  (edge_data (upr 4 P) (up 4 i) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition state P i t E c j y:=And (at_digit P i t E)
  (And (fact (original P) (Succ (raw P)) Natural [c;j])
  (And (fact (original P) (Succ (raw P)) Substitute [i;varcode c;t;y])
       (And (fact (observer P) (Succ (radius P)) Lookup [E;j;demand P]) (Eq j (Add (base_index P) i))))).
Definition live P i:=exists_block 5 (raw P)
  (state (upr 5 P) (up 5 i) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition history P n:=ArithmeticInductionSyntax.before (edge (act shift_term P) (Var 0)) n.

Lemma at_ren P i t E f : rename_formula f (at_digit P i t E)=at_digit (act (rn f) P) (rn f i) (rn f t) (rn f E).
Proof. unfold at_digit;rewrite bounded_digit_rename,ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma at_sub P i t E f : subst_formula f (at_digit P i t E)=at_digit (act (sub f) P) (sub f i) (sub f t) (sub f E).
Proof. unfold at_digit;rewrite bounded_digit_subst,ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma edge_data_ren P i A b E xs f : rename_formula f (edge_data P i A b E xs)=
 edge_data (act (rn f) P) (rn f i) (rn f A) (rn f b) (rn f E) (rn f xs).
Proof. unfold edge_data;cbn [rename_formula];rewrite !at_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma state_ren P i t E c j y f : rename_formula f (state P i t E c j y)=
 state (act (rn f) P) (rn f i) (rn f t) (rn f E) (rn f c) (rn f j) (rn f y).
Proof. unfold state;cbn [rename_formula];rewrite at_ren,!fact_rename;cbn [map rename_term];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma state_sub P i t E c j y f : subst_formula f (state P i t E c j y)=
 state (act (sub f) P) (sub f i) (sub f t) (sub f E) (sub f c) (sub f j) (sub f y).
Proof. unfold state;cbn [subst_formula];rewrite at_sub,!fact_subst;cbn [map subst_term];unfold unary,atom;rewrite ArithmeticCallSyntax.pair_subst,ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma up_ren P k f : act (rn (ArithmeticClauseRenaming.lift_many k f)) (upr k P)=upr k (act (rn f) P).
Proof. destruct P;unfold act;cbn [raw original radius observer label demand ledger width base_index];now rewrite !ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma up_sub P k f : act (sub (ArithmeticGroundHornSyntax.lifts k f)) (upr k P)=upr k (act (sub f) P).
Proof. destruct P;unfold act;cbn [raw original radius observer label demand ledger width base_index];now rewrite !ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma up_assign P k a : act (sub (ArithmeticLocalAssignments.assign k a)) (upr k P)=P.
Proof. destruct P;unfold act;cbn [raw original radius observer label demand ledger width base_index];now rewrite !ArithmeticLocalAssignments.assign_up. Qed.
Lemma edge_ren P i f : rename_formula f (edge P i)=edge (act (rn f) P) (rn f i).
Proof. unfold edge;rewrite ArithmeticBoundedClauseSyntax.block_rename,edge_data_ren,up_ren,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma live_ren P i f : rename_formula f (live P i)=live (act (rn f) P) (rn f i).
Proof. unfold live;rewrite ArithmeticBoundedClauseSyntax.block_rename,state_ren,up_ren,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma live_sub P i f : subst_formula f (live P i)=live (act (sub f) P) (sub f i).
Proof. unfold live;rewrite ArithmeticGroundHornSyntax.block_subst,state_sub,up_sub,ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma live_bounded P i : bounded (live P i).
Proof. apply exists_bounded,bounded_and;[apply digit_bounded|apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|constructor]]]]. Qed.
Definition save G P i t E c j y (El:derives G (Le E (raw P))) (s:derives G (state P i t E c j y)):
 derives G (live P i).
Proof.
 pose (num:=and_left _ _ _ (and_right _ _ _ s)).
 pose (sf:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ s))).
 unfold live;apply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun z=>nth z [y;j;c;E;t] Zero)).
 - intros [|[|[|[|[|z]]]]] I;try lia;cbn [nth];first [exact El|apply ArithmeticDiscreteOrder.reflects;
     first [exact (field_bound _ _ _ Substitute [i;varcode c;t;y] 3 sf)|exact (field_bound _ _ _ Substitute [i;varcode c;t;y] 2 sf)|
            exact (field_bound _ _ _ Natural [c;j] 0 num)|exact (field_bound _ _ _ Natural [c;j] 1 num)]].
 - rewrite state_sub,up_assign,ArithmeticLocalAssignments.assign_up;exact s.
Defined.

Definition use_live G P i goal (L:derives G (live P i))
 (use:forall J f t E c j y,extension G J f -> derives J (state (act (rn f) P) (rn f i) t E c j y) ->
   derives J (rename_formula f goal)) : derives G goal.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact L].
 eapply (use _ _ (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply enter|apply here]. Defined.
Definition use_edge G P i goal (L:derives G (edge P i))
 (use:forall J f A b E xs,extension G J f -> derives J (edge_data (act (rn f) P) (rn f i) A b E xs) ->
   derives J (rename_formula f goal)) : derives G goal.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact L].
 eapply (use _ _ (Var 3) (Var 2) (Var 1) (Var 0));[apply enter|apply here]. Defined.
