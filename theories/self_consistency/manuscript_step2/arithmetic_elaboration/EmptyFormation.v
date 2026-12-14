(** Materialize the universe judgment in the empty paired telescope.  The
    original source context can be arbitrary because its recovered universe
    is a closed expression.  The seven packet witnesses are retained. *)
From ManuscriptArithmeticElaboration Require Export FundedRoot.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticPairDeductions
 ArithmeticBoundedBlockMapping ArithmeticTermTowerBounds ArithmeticScopeCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation W := Allocation.raw_width.
Local Abbreviation V := Allocation.six_width.
Local Abbreviation empty := (atom GEmpty).

Lemma empty_fits G q : derives G (Le empty (W q)).
Proof.
 eapply transitive; [apply (ArithmeticTreeDeductions.numeral_order 26 32); lia|].
 apply ArithmeticPairDeductions.tag_bound.
Qed.

Lemma empty_telescope G q S K (six : derives G (TypingProgram.model (V q) S (Succ (W q)) K)) :
 derives G (NumericFormation.telescope (V q) K Zero empty empty).
Proof.
 pose (a := fun _ : nat => Zero).
 eapply (TypingRows.install _ _ _ _ _ ctx_nil a);
   [exact six|intros i H;apply zero|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|].
 change (derives G (Le (subst_term a (NumericFormation.request ctx_nil)) (V q))).
 apply (NumericFormation.price _ ctx_nil a (W q)); [intros; apply zero|].
 apply ArithmeticTermTowerBounds.height_monotone; vm_compute; lia.
Qed.

Definition judgment q K g := NumericFormation.judgment (V q) K Zero empty empty g.

Theorem install G q S K g v (six : derives G (TypingProgram.model (V q) S (Succ (W q)) K))
 (grade : derives G (fact S (Succ (W q)) Natural [g;v])) : derives G (judgment q K g).
Proof.
 eapply NumericFormation.sort_row; [exact six|exact (empty_telescope _ _ _ _ six)|exact grade|
 apply zero|apply empty_fits|apply empty_fits| | |apply reflexive].
 all:apply ArithmeticDiscreteOrder.reflects;first [exact (field_bound _ _ _ _ _ 0 grade)|
 exact (field_bound _ _ _ _ _ 1 grade)].
Qed.

Definition packet q c d D t A := ArithmeticBoundedQuantifierBlocks.exists_block 7 (Allocation.store q)
 (And (Funded.named (up 7 q) (up 7 c) (up 7 d) (up 7 D) (up 7 t) (up 7 A) Var)
      (judgment (up 7 q) (Var 3) (Var 4))).

Theorem enrich G q c d D t A (src : derives G (Funded.packet q c d D t A)) :
 derives G (packet q c d D t A).
Proof.
 eapply (ArithmeticBoundedBlockMapping.map_block 7); [|exact src].
 match goal with |- derives (?F :: ?J) _ => pose (h := here J F) end.
 apply and_intro; [exact h|].
 pose (models := and_left _ _ _ h).
 pose (grade := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ h))).
 eapply install; [exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ models)))|exact grade].
Qed.

Theorem scheduled G e c d D t A p l (md : ArithmeticSourceTreeInduction.certificate G e)
 (seg : derives G (PacketSchedule.frame e))
 (src : derives G (ArithmeticSourcePremiseInduction.source e c (tj d D t A)))
 (binary : derives G (SourceLengths.binary_row (e 0) (e 1) c p l))
 (height : derives G (Le (SourceLengths.index 814 (e 6) l) (e 2))) :
 derives G (packet (e 3) c d D t A).
Proof. apply enrich; exact (FundedRoot.assembled _ e c d D t A p l md seg src binary height). Qed.
Print Assumptions empty_telescope.
Print Assumptions install.
Print Assumptions scheduled.

Definition inference e c d D t A p l := Imp
 (And (model (e 0) (e 1) (Succ (e 0))) (And (PacketSchedule.frame e)
  (And (ArithmeticSourcePremiseInduction.source e c (tj d D t A))
   (And (SourceLengths.binary_row (e 0) (e 1) c p l) (Le (SourceLengths.index 814 (e 6) l) (e 2))))))
 (packet (e 3) c d D t A).

Lemma bounded_packet q c d D t A : bounded (packet q c d D t A).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.exists_bounded, bounded_and; [|apply fact_bounded].
 unfold Funded.named, SourcePacket.formation.
 repeat first [apply Funded.bounded_models | apply Funded.bounded_tag | apply fact_bounded |
               apply bounded_and | apply ArithmeticBoundedQuantifierBlocks.alls_bounded | apply bounded_imp].
Qed.

Lemma bounded_matrix e c d D t A p l : bounded (inference e c d D t A p l).
Proof.
 apply bounded_imp; [|apply bounded_packet].
 pose proof (FundedRoot.bounded_matrix e c d D t A p l) as paid.
 inversion paid; assumption.
Qed.

Definition sentence := Nat.iter 15 All
 (inference (fun i => Var (7+i)) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).

Local Ltac field_of h := first [exact h | exact (and_left _ _ _ h) |
 let tail := constr:(and_right _ _ _ h) in field_of tail].

Theorem closed : derives [] sentence.
Proof.
 unfold sentence; cbn [Nat.iter]; do 15 apply all_intro; apply imp_intro.
 match goal with |- derives (?F :: ?J) _ => pose (h := here J F) end.
 eapply (scheduled _ (fun i => Var (7+i)) _ _ _ _ _ (Var 1) (Var 0));
   field_of h.
Qed.
Print Assumptions bounded_matrix.
Print Assumptions closed.
