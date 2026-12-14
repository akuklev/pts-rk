(** Install both fields of a dependent lookup after inserting a declaration.
    The representative classifier is shifted once. Other measured formations
    at that occurrence can use Choice.lookup on the resulting two rows. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticLookupConstructors ArithmeticCallSyntax
 ArithmeticContextInsertionSyntax ArithmeticCheckerFacts ArithmeticOrderDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation ext := TypingProgram.extend.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Definition args D E A g i u y j k := nth k [D;E;A;g;i;u;y;j] Zero.
Definition index (new : bool) (i : term) := (if new then Zero else Succ i).

Theorem extend G (new : bool) b W R V H D E A g i u y j
 (raw : derives G (model W R (Succ W))) (six : derives G (TypingProgram.model V R (Succ W) H))
 (fields : Workspace.small G (args D E A g i u y j) b)
 (rw : derives G (Le (Workspace.price b) W)) (sw : derives G (Le (Workspace.price b) V))
 (code : derives G (row W R Code [if new then D else A]))
 (shifted : derives G (row W R Shift [Zero;if new then A else u;y]))
 (previous : derives G (if new then Eq Zero Zero else Faithful.output W R V H D E i u j)) :
 derives G (Faithful.output W R V H (ext D A) (ext E g) (index new i) y (if new then g else j)).
Proof.
 assert (fee : derives G (Le (invoke Lookup [ext D A;index new i;y]) W)).
 { pose (a := args D E A g i u y j).
   pose proof (Workspace.pay G (invoke Lookup [ext (Var 0) (Var 2);index new (Var 4);Var 6]) a b
      ltac:(destruct new; vm_compute;lia) fields) as bill.
   rewrite ArithmeticCallSyntax.invoke_subst in bill; cbn [map] in bill.
   unfold ext in bill; rewrite ArithmeticContextInsertionSyntax.binary_subst in bill.
   destruct new; exact (transitive _ _ _ _ bill rw). }
 apply and_intro.
 - destruct new.
   + exact (ArithmeticLookupConstructors.zero G W R D A y raw code shifted fee).
   + exact (ArithmeticLookupConstructors.successor G W R D A i u y raw code (and_left _ _ _ previous) shifted fee).
 - eapply (GradeSplice.install G new b V R (Succ W) H E g i j six).
   + exact (and_intro _ _ _ (fields 1) (and_intro _ _ _ (fields 3) sw)).
   + exact (fields 4).
   + exact (fields 7).
   + destruct new; [exact previous|exact (and_right _ _ _ previous)].
Qed.
Print Assumptions extend.
