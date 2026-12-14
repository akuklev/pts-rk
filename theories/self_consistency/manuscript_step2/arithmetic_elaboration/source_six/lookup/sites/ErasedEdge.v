(** Match an erased shift constructed from the lower Code against the Code
    independently selected by the upper classifier site. *)
From Stdlib Require Import List.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews ErasureFunction.
From ManuscriptErasureShift Require Allocated Carrier.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallArguments ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op args:=(fact R (Succ W) op args).
Theorem selected G S H U P z W R T L n t a v b
 (old:derives G(TypingProgram.model S P(Succ U)H)) (small:derives G(model U P(Succ U)))
 (raw:derives G(model W R(Succ W))) (six:derives G(TypingProgram.model T R(Succ W)L))
 (s:derives G(Le S z)) (u:derives G(Le U z))
 (rw:derives G(Le(Carrier.receiver z)W)) (rt:derives G(Le(Carrier.receiver z)T))
 (lower:derives G(row S H Code [n;t;a])) (tagged:derives G(row U P Shift [Zero;t;v]))
 (upper:derives G(row T L Code [Succ n;v;b])):
 derives G(row W R Shift [Zero;a;b]).
Proof.
 pose (written:=Allocated.at_receiver G S H U P z W R T L n Zero t a v s u rw rt small old raw six
   (zero _ _) lower tagged).
 eapply ex_elim;[exact written|].
 match goal with |- derives (?F::?J) _ => pose (m:=ArithmeticSourceModelWitnesses.under_binder G F);
   pose (pair:=and_right _ _ _ (here J F)) end.
 pose proof (m _ six) as M;rewrite TypingViews.model_ren in M.
 pose proof (m _ raw) as R0;rewrite model_rename in R0.
 pose proof (m _ upper) as C;rewrite fact_rename in C.
 pose (eq:=ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ M R0 (and_right _ _ _ pair) C).
 unfold shift_formula;rewrite fact_rename.
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity|exact eq|exact(and_left _ _ _ pair)].
Qed.
Print Assumptions selected.
