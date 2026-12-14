(** Build the numerical history of an unrestricted operand down any mixed
    spine of product codomains and lambda bodies in an original Substitute.
    The only path input is a table of the source subterms. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticBinaryConstructors ArithmeticDiscreteOrder
 ArithmeticFactTransport ArithmeticSubstitutionNodeView ArithmeticDigitUniqueness ArithmeticDigitCertificates
 ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticSubstitutionVariableValues.
From ObserverSubstitution Require Import VariableWitness ShiftTrace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Local Abbreviation sh:=shift_term.
Local Abbreviation rn:=rename_term.
Local Abbreviation storage:=ArithmeticNormalHistorySyntax.storage.
Definition branch T w i A b:=And
 (Or (digitF T w i (binary TPi A b)) (digitF T w i (binary TLam A b)))
 (digitF T w (Succ i) b).
Definition edge W T w i:=exists_block 2 W (branch (up 2 T) (up 2 w) (up 2 i) (Var 1) (Var 0)).
Definition spine W T w n:=ArithmeticInductionSyntax.before (edge (sh W) (sh T) (sh w) (Var 0)) n.
Definition point W R T w root i t v y L:=And (digitF T w i t)
 (And (fact R (Succ W) Substitute [i;v;t;y]) (ShiftTrace.history W R Zero v root i L)).
Definition reached W R T w root i:=exists_block 4 (storage W)
 (point (up 4 W) (up 4 R) (up 4 T) (up 4 w) (up 4 root) (up 4 i) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma branch_ren T w i A b f:rename_formula f (branch T w i A b)=branch (rn f T) (rn f w) (rn f i) (rn f A) (rn f b).
Proof. unfold branch;cbn [rename_formula];rewrite !bounded_digit_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma edge_ren W T w i f:rename_formula f (edge W T w i)=edge (rn f W) (rn f T) (rn f w) (rn f i).
Proof. unfold edge;rewrite ArithmeticBoundedClauseSyntax.block_rename,branch_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma point_ren W R T w root i t v y L f:rename_formula f (point W R T w root i t v y L)=
 point (rn f W) (rn f R) (rn f T) (rn f w) (rn f root) (rn f i) (rn f t) (rn f v) (rn f y) (rn f L).
Proof. unfold point;cbn [rename_formula];rewrite bounded_digit_rename,fact_rename,ShiftTrace.history_rename;reflexivity. Qed.
Lemma point_sub W R T w root i t v y L f:subst_formula f (point W R T w root i t v y L)=
 point (subst_term f W) (subst_term f R) (subst_term f T) (subst_term f w) (subst_term f root)
 (subst_term f i) (subst_term f t) (subst_term f v) (subst_term f y) (subst_term f L).
Proof. unfold point;cbn [subst_formula];rewrite bounded_digit_subst,fact_subst,ShiftTrace.history_subst;reflexivity. Qed.
Lemma reached_ren W R T w root i f:rename_formula f (reached W R T w root i)=
 reached (rn f W) (rn f R) (rn f T) (rn f w) (rn f root) (rn f i).
Proof. unfold reached;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma reached_sub W R T w root i f:subst_formula f (reached W R T w root i)=
 reached (subst_term f W) (subst_term f R) (subst_term f T) (subst_term f w) (subst_term f root) (subst_term f i).
Proof. unfold reached;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma reached_bounded W R T w root i:bounded (reached W R T w root i).
Proof. apply exists_bounded,bounded_and;[apply digit_bounded|apply bounded_and;[apply fact_bounded|apply ShiftTrace.history_bounded]]. Qed.

Definition put G W R T w root i t v y L (D:derives G (digitF T w i t))
 (S0:derives G (fact R (Succ W) Substitute [i;v;t;y])) (H:derives G (ShiftTrace.history W R Zero v root i L)):
 derives G (reached W R T w root i).
Proof.
 unfold reached;apply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun k=>nth k [L;y;v;t] Zero)).
 - intros [|[|[|[|k]]]] I;try lia;cbn [nth];[exact (ShiftTrace.table_storage _ _ _ _ _ _ _ _ H)|..].
   all:apply ArithmeticNormalHistoryConstructors.length_storage,ArithmeticDiscreteOrder.reflects;
     first [exact (field_bound _ _ _ Substitute [i;v;t;y] 3 S0)|exact (field_bound _ _ _ Substitute [i;v;t;y] 1 S0)|
            exact (field_bound _ _ _ Substitute [i;v;t;y] 2 S0)].
 - rewrite point_sub,!ArithmeticLocalAssignments.assign_up;apply and_intro;[exact D|apply and_intro;assumption].
Defined.
Definition use_reached G W R T w root i goal (H:derives G (reached W R T w root i))
 (use:forall J f t v y L, extension G J f ->
  derives J (point (rn f W) (rn f R) (rn f T) (rn f w) (rn f root) (rn f i) t v y L)->
  derives J (rename_formula f goal)) : derives G goal.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];eapply (use _ _ (Var 3) (Var 2) (Var 1) (Var 0));[apply enter|apply here]. Defined.
Definition use_edge G W T w i goal (H:derives G (edge W T w i))
 (use:forall J f A b,extension G J f-> derives J (branch (rn f T) (rn f w) (rn f i) A b)->
 derives J (rename_formula f goal)):derives G goal.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];eapply (use _ _ (Var 1) (Var 0));[apply enter|apply here]. Defined.

Local Ltac transport_proof mv h:=let z:=fresh in pose proof (mv _ h) as z;
 rewrite ?edge_ren,?point_ren,?model_rename,?fact_rename,?bounded_digit_rename,?ShiftTrace.history_rename in z;
 cbn [rename_term map] in z;exact z.

Definition descend G (product:bool) W R T w root i t v y L A b
 (M:derives G (model W R (Succ W))) (H:derives G (point W R T w root i t v y L))
 (P:derives G (digitF T w i (binary (if product then TPi else TLam) A b))) (B:derives G (digitF T w (Succ i) b)):
 derives G (reached W R T w root (Succ i)).
Proof.
 pose (tag:=if product then TPi else TLam).
 pose (E:=ArithmeticDigitUniqueness.unique G T w i _ _ (ArithmeticDigitCertificates.forget_bounds _ _ _ _ _ (and_left _ _ _ H))
              (ArithmeticDigitCertificates.forget_bounds _ _ _ _ _ P)).
 assert (S0:derives G (fact R (Succ W) Substitute [i;v;binary tag A b;y])).
 { eapply (ArithmeticFactTransport.transport _ _ _ _ [i;v;t;y]);[|exact (and_left _ _ _ (and_right _ _ _ H))].
   repeat split;first [exact E|apply eq_reflexivity|exact tt]. }
 pose (HT:=and_right _ _ _ (and_right _ _ _ H)).
 unfold tag in S0;destruct product.
 all:let mode:=lazymatch type of S0 with context [binary TPi _ _]=>constr:(ArithmeticBinaryConstructors.PiNode)
                      | _=>constr:(ArithmeticBinaryConstructors.LamNode) end in
   pose proof (ArithmeticSubstitutionNodeView.node_view G mode _ _ _ _ _ _ _ M S0) as view;
   unfold ArithmeticSubstitutionNodeView.result in view;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view];
   unfold ArithmeticQuantifierBlocks.raise;rewrite reached_ren;
   match goal with |- derives (?p::?C) _ =>
     pose (mv:=enter G 3 W p);pose proof (and_right _ _ _ (here C p)) as rows;
     pose proof (and_left _ _ _ rows) as shifted;
     pose proof (and_right _ _ _ (and_right _ _ _ rows)) as child end;
   pose (f:=fun i=>3+i);
   eapply put;[transport_proof mv B|exact child|];
   eapply ShiftTrace.extend;[transport_proof mv HT|apply ArithmeticDiscreteOrder.reflects;
   exact (field_bound _ _ _ Substitute [Succ (rn f i);Var 0;rn f b;Var 1] 0 child)|exact shifted].
Defined.

Definition step G W R T w root i (M:derives G (model W R (Succ W)))
 (H:derives G (reached W R T w root i)) (E:derives G (edge W T w i)) :
 derives G (reached W R T w root (Succ i)).
Proof.
 eapply use_reached;[exact H|];intros J f t v y L mv pt;rewrite reached_ren.
 assert (m:derives J (model (rn f W) (rn f R) (Succ (rn f W)))) by (transport_proof mv M).
 assert (ed:derives J (edge (rn f W) (rn f T) (rn f w) (rn f i))) by (transport_proof mv E).
 eapply use_edge;[exact ed|];intros K g A b push br;rewrite reached_ren.
 pose proof (push _ pt) as p;rewrite point_ren in p.
 pose proof (push _ m) as raw;rewrite model_rename in raw.
 eapply or_elim;[exact (and_left _ _ _ br)|eapply (descend _ true)|eapply (descend _ false)];
   [apply under;exact raw|apply under;exact p|apply here|apply under;exact (and_right _ _ _ br)|
    apply under;exact raw|apply under;exact p|apply here|apply under;exact (and_right _ _ _ br)].
Defined.
Definition invariant W R T w root n:=Imp (Le (Var 0) (sh n))
 (reached (sh W) (sh R) (sh T) (sh w) (sh root) (Var 0)).
Theorem build G W R T w root n t y (M:derives G (model W R (Succ W)))
 (D:derives G (digitF T w Zero t)) (S0:derives G (fact R (Succ W) Substitute [Zero;root;t;y]))
 (P:derives G (spine W T w n)) : derives G (reached W R T w root n).
Proof.
 pose (edges:=ArithmeticDomainDeductions.fresh_all G _ P).
 assert (Z:derives G (reached W R T w root Zero)).
 { eapply put;[exact D|exact S0|apply ShiftTrace.singleton,ArithmeticDiscreteOrder.reflects;
      exact (field_bound _ _ _ Substitute [Zero;root;t;y] 1 S0)]. }
 assert (I:derives G (All (invariant W R T w root n))).
 { apply induct.
   - apply bounded_imp;[constructor|apply reached_bounded].
   - unfold invariant,inst;cbn [subst_formula];rewrite reached_sub,!instantiate_shift_term;apply imp_intro,under,Z.
   - pose proof (renaming _ _ S M) as ready;rewrite model_rename in ready.
     apply all_intro,imp_intro;unfold invariant;cbn [subst_formula];rewrite reached_sub,!next_shift.
     apply imp_intro;match goal with |- derives ?J _=>assert (small:derives J (Le (Var 0) (sh n)))
        by (eapply transitive;[apply successor_right,reflexive|apply here]) end.
     eapply step;[do 2 apply under;exact ready|eapply imp_elim;[apply under,here|exact small]|].
     eapply imp_elim;[eapply imp_elim;[do 2 apply under;exact edges|exact small]|apply here]. }
 pose proof (all_elim _ _ n I) as last;unfold inst,invariant in last;cbn [subst_formula] in last;
   rewrite reached_sub,!instantiate_shift_term in last;exact (imp_elim _ _ _ last (reflexive _ _)).
Defined.

Definition selected_data W R root n b v y L:=And (ShiftTrace.history W R Zero v root n L)
 (And (fact R (Succ W) Substitute [n;v;unary TVar b;y]) (Eq y v)).
Definition selected W R root n b:=exists_block 3 (storage W)
 (selected_data (up 3 W) (up 3 R) (up 3 root) (up 3 n) (up 3 b) (Var 2) (Var 1) (Var 0)).
Lemma data_ren W R root n b v y L f:rename_formula f (selected_data W R root n b v y L)=
 selected_data (rn f W) (rn f R) (rn f root) (rn f n) (rn f b) (rn f v) (rn f y) (rn f L).
Proof. unfold selected_data;cbn [rename_formula];rewrite ShiftTrace.history_rename,fact_rename;cbn [map];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma data_sub W R root n b v y L f:subst_formula f (selected_data W R root n b v y L)=
 selected_data (subst_term f W) (subst_term f R) (subst_term f root) (subst_term f n) (subst_term f b)
 (subst_term f v) (subst_term f y) (subst_term f L).
Proof. unfold selected_data;cbn [subst_formula];rewrite ShiftTrace.history_subst,fact_subst;cbn [map];unfold unary,atom;rewrite ArithmeticCallSyntax.pair_subst,ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma selected_ren W R root n b f:rename_formula f (selected W R root n b)=
 selected (rn f W) (rn f R) (rn f root) (rn f n) (rn f b).
Proof. unfold selected;rewrite ArithmeticBoundedClauseSyntax.block_rename,data_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition finish G W R root n b v y L (M:derives G (model W R (Succ W)))
 (N:derives G (fact R (Succ W) Natural [b;n]))
 (S0:derives G (fact R (Succ W) Substitute [n;v;unary TVar b;y]))
 (H:derives G (ShiftTrace.history W R Zero v root n L)) : derives G (selected W R root n b).
Proof.
 unfold selected;apply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun k=>nth k [L;y;v] Zero)).
 - intros [|[|[|k]]] I;try lia;cbn [nth];[exact (ShiftTrace.table_storage _ _ _ _ _ _ _ _ H)|..].
   all:apply ArithmeticNormalHistoryConstructors.length_storage,ArithmeticDiscreteOrder.reflects;
     first [exact (field_bound _ _ _ Substitute [n;v;unary TVar b;y] 3 S0)|exact (field_bound _ _ _ Substitute [n;v;unary TVar b;y] 1 S0)].
 - rewrite data_sub,!ArithmeticLocalAssignments.assign_up;apply and_intro;[exact H|apply and_intro;[exact S0|]].
   exact (ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ M N S0).
Defined.

Theorem selected_operand G W R T w root n t y b (M:derives G (model W R (Succ W)))
 (D:derives G (digitF T w Zero t)) (S0:derives G (fact R (Succ W) Substitute [Zero;root;t;y]))
 (P:derives G (spine W T w n)) (F:derives G (digitF T w n (unary TVar b)))
 (N:derives G (fact R (Succ W) Natural [b;n])) : derives G (selected W R root n b).
Proof.
 eapply use_reached;[exact (build G W R T w root n t y M D S0 P)|].
 intros J f s v z L mv pt;rewrite selected_ren.
 pose proof (mv _ F) as fd;rewrite bounded_digit_rename,ArithmeticArgumentPruning.unary_rename in fd.
 pose (E:=ArithmeticDigitUniqueness.unique _ _ _ _ _ _
   (ArithmeticDigitCertificates.forget_bounds _ _ _ _ _ (and_left _ _ _ pt))
   (ArithmeticDigitCertificates.forget_bounds _ _ _ _ _ fd)).
 eapply (finish J _ _ _ _ _ v z L);[transport_proof mv M|transport_proof mv N| |exact (and_right _ _ _ (and_right _ _ _ pt))].
 eapply (ArithmeticFactTransport.transport _ _ _ _ [rn f n;v;s;z]);[|exact (and_left _ _ _ (and_right _ _ _ pt))].
 repeat split;first [exact E|apply eq_reflexivity|exact tt].
Qed.

Definition sentence:=Nat.iter 9 All
 (Imp (model (Var 8) (Var 7) (Succ (Var 8)))
 (Imp (digitF (Var 6) (Var 5) Zero (Var 2))
 (Imp (fact (Var 7) (Succ (Var 8)) Substitute [Zero;Var 4;Var 2;Var 1])
 (Imp (spine (Var 8) (Var 6) (Var 5) (Var 3))
 (Imp (digitF (Var 6) (Var 5) (Var 3) (unary TVar (Var 0)))
 (Imp (fact (Var 7) (Succ (Var 8)) Natural [Var 0;Var 3])
 (selected (Var 8) (Var 7) (Var 4) (Var 3) (Var 0)))))))).
Theorem universal:derives [] sentence.
Proof. do 9 apply all_intro;do 6 apply imp_intro;eapply selected_operand;
 first [apply here|apply under,here|do 2 apply under;apply here|do 3 apply under;apply here|
        do 4 apply under;apply here|do 5 apply under;apply here]. Qed.
Print Assumptions build.
Print Assumptions universal.
