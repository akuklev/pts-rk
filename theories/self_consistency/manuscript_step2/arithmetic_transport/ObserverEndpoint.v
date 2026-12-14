(** The same original raw model and six-rule typing table as the terminal
    classifier. All observer-table laws are constructed except the priced
    transformation of four bounded witnesses across one actual beta step. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks.
From ManuscriptArithmeticTerminal Require FreshTest.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts GradeInduction StoppedHead.
From ManuscriptArithmeticTransport Require Import ObservationGrid ObserverTable.
From ManuscriptArithmeticTransport Require FreshContradiction StepWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation sh:=shift_term.
Local Abbreviation fresh:=FreshTest.var0.
Local Abbreviation one:=(Succ Zero).
Lemma exclude G L p W V R H M c t (model:derives G(TypingProgram.model V R (Succ W) H))
 (raw:derives G(ArithmeticCheckerFacts.model W R (Succ W))) (index:derives G(fact R (Succ W) Natural [nc 0;Zero]))
 (space:derives G(Le FreshContradiction.query V))
 (rebuild:derives G(StepWitnesses.service L (parameters V p) V H M))
 (type:derives G(typed V H one probe_types probe_grades c t fresh Zero)) (stop:derives G(stopped V H t))
 (room:derives G(Le c M)):derives G Bot.
Proof.
 eapply ex_elim;[exact (ObserverTable.build G L V M p)|].
 match goal with |- derives (?A::?C) _ => pose proof (and_right _ _ _ (here C A)) as laws end.
 pose proof (and_left _ _ _ laws) as rep;pose proof (and_right _ _ _ laws) as flags.
 pose proof (and_left _ _ _ flags) as growth;pose proof (and_right _ _ _ flags) as ends.
 pose proof (renaming _ _ S rebuild) as b;rewrite StepWitnesses.service_ren in b.
 pose proof (renaming _ _ S model) as md;rewrite TypingViews.model_ren in md.
 pose proof (renaming _ _ S raw) as r;rewrite ArithmeticCheckerFacts.model_rename in r.
 pose proof (renaming _ _ S index) as z;rewrite fact_rename in z.
 pose proof (renaming _ _ S type) as ty;unfold typed in ty;rewrite fact_rename in ty.
 pose proof (renaming _ _ S stop) as n;rewrite stop_ren in n.
 eapply FreshContradiction.exclude;[apply under;exact md|apply under;exact r|apply under;exact z|apply under;exact (renaming _ _ S space)|
 exact growth|exact (and_left _ _ _ ends)|eapply StepWitnesses.steps;[exact rep|apply under;exact b]|exact (and_right _ _ _ ends)|
 apply under;exact ty|apply under;exact n|apply under;exact (renaming _ _ S room)].
Qed.
Definition matrix L p W V R H M c t:=Imp (TypingProgram.model V R (Succ W) H)
 (Imp (ArithmeticCheckerFacts.model W R (Succ W)) (Imp (fact R (Succ W) Natural [nc 0;Zero])
 (Imp (Le FreshContradiction.query V) (Imp (StepWitnesses.service L (parameters V p) V H M)
 (Imp (typed V H one probe_types probe_grades c t fresh Zero) (Imp (stopped V H t) (Not (Le c M)))))))).
Definition sentence L:=ArithmeticQuantifierBlocks.alls 7
 (matrix L (fun i=>nth i [Var 6;Var 5;Var 4;Var 3;Var 2;Var 1;Var 0] Zero) (Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
(** The ceiling template can use the seven bound inputs. *)
Theorem uniform L:derives [] (sentence L).
Proof.
 do 7 apply all_intro;do 8 apply imp_intro.
 eapply exclude;[do 7 apply under;apply here|do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|
 do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Qed.
Print Assumptions uniform.
