(** Put the compressed survivor certificate in the existing 2048-position
    round bank. The lookup donors have arbitrary widths. *)
From ManuscriptPassVariableDeletion Require Import Recovered.
From ManuscriptPassTelescope Require Import Survivors.
From ManuscriptRoundPropagation Require Import Room Bank Actions.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram HeadFacts.
From ManuscriptPassPreservation Require VariablePremises VariableCertificate.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump ArithmeticTermTowerBounds ArithmeticContextLookupModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma room G v B (fit:derives G (Le B (it 1204 v))) :
  derives G (Le (ArithmeticContextLookupModelSyntax.completion_limit B) (Room.raw v)).
Proof. eapply transitive;[apply Recovered.price|]. change (derives G (Le (it 76 B) (it (76+1204) v)));rewrite ArithmeticTermTowerBounds.iterate_add.
  exact (ArithmeticTermTowerBounds.monotone 76 _ _ _ fit). Qed.
Theorem put G v R (a p e:RoundLogic.env) k C u i j h B S idx
  (bank:banks G e) (m:derives G (Bank.models (Room.records v R a)))
  (mapping:derives G (Survivors.mapped e k C (p 1) u)) (old:derives G (LookupBanks.rows e 0 Lookup [C;i;h]))
  (sub:derives G (LookupBanks.rows e 10 Substitute [k;u;h;p 3])) (bump:derives G (ArithmeticIndexBump.bump k j i))
  (base:derives G (model B S (Succ B))) (fit:derives G (Le B (it 1204 v))) (tel:derives G (fact S (Succ B) Context [p 0;p 1]))
  (scope:derives G (fact R (Succ (Room.raw v)) Scope [p 0;var idx]))
  (num:derives G (fact R (Succ (Room.raw v)) Natural [idx;j]))
  (grade:derives G (HeadFacts.lookup (Room.six v) (a 0) (p 2) j (p 4)))
  (wf:derives G (VariablePremises.wf (Room.six v) (a 0) (p 0) (p 1) (p 2)))
  (eg:derives G (Le (p 2) (Room.raw v))) (vg:derives G (Le (p 4) (Room.raw v))) :
  derives G (Actions.output p (Room.records v R a) (var idx) (var idx)).
Proof.
  pose (br:=transitive _ _ _ _ fit (ArithmeticTermTowerBounds.height_monotone 1204 1280 ltac:(lia) G v)).
  pose (six:=and_left _ _ _ (and_right _ _ _ m)).
  pose (labels:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ m))).
  assert (pay:derives G (VariableCertificate.room (Room.six v) (Room.raw v) (p 0) (p 1) (p 2) (p 4) (Room.raw v))).
  { unfold VariableCertificate.room;rewrite Room.raw_to_six;apply and_intro;[apply reflexive|apply and_intro];
    [exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 tel) br)|apply and_intro];
    [exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 tel) br)|apply and_intro;[exact eg|apply and_intro;[exact vg|apply reflexive]]]. }
  apply (Actions.put _ _ _ (VariablePremises.proof_of idx)).
  eapply Recovered.paired;[exact bank|exact mapping|exact old|exact sub|exact bump|exact base|exact (and_left _ _ _ m)|
    exact (room _ _ _ fit)|exact tel|exact scope|exact num|exact grade|exact six|exact labels|exact wf|exact pay|].
  rewrite Room.raw_to_six;apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Print Assumptions put.
