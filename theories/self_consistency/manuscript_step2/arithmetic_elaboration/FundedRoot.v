(** Closed bounded-matrix consequence of the shared 814-stride scheduler.
    All four finite tables are funded inside the conclusion. *)
From ManuscriptArithmeticElaboration Require Export Scheduled Funded.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Theorem assembled G e c d D t A p l (original:certificate G e)(seg:derives G(PacketSchedule.frame e))
 (src:derives G(source e c(tj d D t A)))(binary:derives G(SourceLengths.binary_row(e 0)(e 1)c p l))
 (height:derives G(Le(SourceLengths.index 814(e 6)l)(e 2))):derives G(Funded.packet(e 3)c d D t A).
Proof.
 eapply(Scheduled.scheduled _ e c d D t A p l _ original seg src binary height).
 intros J f mf q fits P. rewrite Funded.packet_ren. exact(Funded.build _ _ _ _ _ _ _ _ P fits).
Qed.
Definition inference e c d D t A p l:=Imp
 (And(model(e 0)(e 1)(Succ(e 0)))(And(PacketSchedule.frame e)(And(source e c(tj d D t A))
 (And(SourceLengths.binary_row(e 0)(e 1)c p l)(Le(SourceLengths.index 814(e 6)l)(e 2))))))
 (Funded.packet(e 3)c d D t A).
Lemma bounded_matrix e c d D t A p l:bounded(inference e c d D t A p l).
Proof. unfold inference,PacketSchedule.frame,source,SourceLengths.binary_row.
 repeat first[apply Funded.bounded_result|apply ArithmeticHornModelSubstitution.original_model_bounded|
 apply ArithmeticTowerSyntax.segment_bounded|apply ArithmeticBoundedDigits.digit_bounded|
 apply fact_bounded|apply bounded_imp|apply bounded_and|constructor].
Qed.
Definition sentence:=Nat.iter 15 All (inference(fun i=>Var(7+i))(Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Local Ltac take h:=first[exact h|exact(and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in take t].
Theorem closed:derives [] sentence.
Proof.
 unfold sentence;cbn[Nat.iter];do 15 apply all_intro;unfold inference;apply imp_intro.
 match goal with |-derives (?F::?J) _=>pose (h:=here J F) end.
 eapply (assembled _ (fun i=>Var(7+i)) _ _ _ _ _ (Var 1)(Var 0));take h.
Qed.
Print Assumptions assembled.
Print Assumptions bounded_matrix.
Print Assumptions closed.
