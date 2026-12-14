(** Literal private-table obstruction: an ignored constant lambda forces every
    affordable formed domain into the eager bank at its arrow-to-ground token. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions.
From PTSrk.FiniteObservations Require Import ObservationProgram.
From ObserverExpansion Require Rows BankSyntax Bank Membership OriginalApp TokenFlow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation g:=(atom NZero).
Local Abbreviation sw:=(atom CSort).
Local Abbreviation aw:=(unary CAbstraction sw).
Local Abbreviation const a A:=(binary TLam A (unary TSort a)).
Definition inputs B T K a E A R m i:=nth i [B;T;K;a;E;const a A;R;m] Zero.
Theorem forces G B T K a E A R m bank xs
 (MD:derives G (ObservationProgram.model T R m K)) (pay:Rows.room G T B)
 (fields:Rows.fits G B [a;E;A;unary TSort a;xs;g;sw;pair_term xs g;aw])
 (D:derives G (fact K (Succ T) Context [xs]))
 (C:derives G (BankSyntax.cover (inputs B T K a E A R m) (Succ B) bank)):
 derives G (fact K (Succ T) Maximum [bank;pair_term xs g]).
Proof.
 pose (ts:=[a;E;A;unary TSort a;xs;g;sw;pair_term xs g;aw]).
 pose (z:=inputs B T K a E A R m).
 pose (lim:=Rows.field_at _ _ _ 7 fields).
 eapply (Bank.previous _ z (Succ B) bank (pair_term xs g));[exact C|apply ArithmeticSuccessorDeductions.successor_monotone,lim|].
 apply and_intro.
 - eapply OriginalApp.arrow;[exact MD|eapply TokenFlow.ground;[exact MD|]|exact D|].
   + eapply transitive;[Rows.charge G B ts fields (invoke Scope[g])|exact pay].
   + eapply transitive;[Rows.charge G B ts fields (invoke Scope[Var 7])|exact pay].
 - eapply (Membership.offer _ z _ aw);[exact (Rows.field_at _ _ _ 8 fields)|].
   eapply (Rows.abstraction _ _ _ _ _ B);[exact MD|exact pay| |].
   + cbn [Rows.fits];repeat split;first [exact tt|exact (Rows.field_at _ _ _ 0 fields)|exact (Rows.field_at _ _ _ 1 fields)|
     exact (Rows.field_at _ _ _ 2 fields)|exact (Rows.field_at _ _ _ 3 fields)|exact (Rows.field_at _ _ _ 4 fields)|
     exact (Rows.field_at _ _ _ 5 fields)|exact (Rows.field_at _ _ _ 6 fields)].
   + apply (ObservationProgram.sort_observed _ _ _ _ _ _ _ MD);eapply transitive;[Rows.charge G B ts fields
      (invoke Tree [Var 0;binary GExtend (Var 1)(Var 4);Var 3;Var 5;Var 6])|exact pay].
Qed.
Print Assumptions forces.
