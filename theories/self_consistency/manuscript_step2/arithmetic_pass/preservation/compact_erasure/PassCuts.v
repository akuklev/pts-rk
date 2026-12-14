(** Endpoints for the firing and dependent application joins. Scratch
    witnesses for full-Code commutation are eliminated by ErasedCut.select. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionModelRecovery ArithmeticScopeViews ArithmeticBinaryConstructors.
From ManuscriptPassCompactErasure Require ErasedCut.
From ManuscriptPassJoins Require Import PassErasure BetaJoin.
From ManuscriptSourceSix Require Import ChurchCongruence.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R (Succ W) H).
Local Abbreviation sc W R n t := (fact R (Succ W) Scope [n;t]).
Local Abbreviation sub W R u b t := (fact R (Succ W) Substitute [Zero;u;b;t]).
Local Abbreviation size := ArithmeticSubstitutionModelRecovery.size.

(** Literal full-term substitution with all three six-Code rows. *)
Definition cut S H C T n arg body term v b y :=
  And (erases S H n arg v) (And (erases S H (Succ n) body b)
  (And (sub C T arg body term) (erases S H n term y))).

Theorem local_row G S H C T W R m n arg body term v b y
  (source:derives G (six S H C T)) (original:derives G (raw C T))
  (dst:derives G (raw W R)) (room:derives G (Le (size m) W))
  (av:derives G (sc W R n v)) (ab:derives G (sc W R (Succ n) b))
  (nm:derives G (Le n m)) (vm:derives G (Le v m)) (bm:derives G (Le b m))
  (full:derives G (cut S H C T n arg body term v b y)) : derives G (sub W R v b y).
Proof.
  pose (rest:=and_right _ _ _ full). pose (last:=and_right _ _ _ rest).
  eapply ErasedCut.from_fields;[exact original|exact source|exact original|exact source|exact dst|
    exact room|apply zero|exact av|exact ab|exact nm|exact vm|exact bm|exact (and_left _ _ _ full)|
    exact (and_left _ _ _ rest)|exact (and_left _ _ _ last)|exact (and_right _ _ _ last)].
Qed.

Theorem fired G S H P L V K W R m C T I N n ef eu f u b v y arg body term
  (src:derives G (six S H W R)) (app:derives G (six P L W R)) (dst:derives G (six V K W R))
  (raw_model:derives G (raw W R)) (ar:derives G (Le (Receiver.raw_width S) W))
  (app_room:derives G (Le (Receiver.width S) P)) (grow:derives G (Le P V))
  (room:derives G (Le (BetaJoin.limit (Add W P)) V))
  (orig:derives G (raw C T)) (coded:derives G (six I N C T))
  (paid:derives G (Le (size m) W)) (before:derives G (sc W R n u)) (fn:derives G (sc W R n (lam dummy b)))
  (arg_out:derives G (sc W R n v)) (nm:derives G (Le n m)) (vm:derives G (Le v m)) (bm:derives G (Le b m))
  (full:derives G (cut I N C T n arg body term v b y))
  (operator:derives G (path S H n ef f (lam dummy b))) (operand:derives G (path S H n eu u v)) :
  derives G (path V K n V (ap f u) y).
Proof.
  eapply PassErasure.fire;[exact src|exact app|exact dst|exact raw_model|exact ar|exact app_room|exact grow|exact room|
    exact before|exact fn|exact arg_out| |exact operator|exact operand].
  pose (bb:=and_right _ _ _ (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode W R n dummy b raw_model fn)).
  exact (local_row G I N C T W R m n arg body term v b y coded orig raw_model paid arg_out bb nm vm bm full).
Qed.

Theorem classifier G S H A O P L V K W R C T I N m n eb eu s t u v x y
   u0 s0 x0 v0 t0 y0
  (src:derives G (six S H W R)) (abs:derives G (six A O W R))
  (app:derives G (six P L W R)) (dst:derives G (six V K W R)) (raw_model:derives G (raw W R))
  (reserve:derives G (Le (SignedApplication.base S dummy) W))
  (abs_room:derives G (Le (ChurchCongruence.shell S dummy) A))
  (ar:derives G (Le (Receiver.raw_width A) W)) (app_room:derives G (Le (Receiver.width A) P))
  (grow:derives G (Le P V)) (room:derives G (Le (BetaJoin.limit (Add W P)) V))
  (orig:derives G (raw C T)) (coded:derives G (six I N C T))
  (paid:derives G (Le (size m) W))
  (sb:derives G (sc W R (Succ n) s)) (su:derives G (sc W R n u))
  (fn:derives G (sc W R n (lam dummy t))) (sv:derives G (sc W R n v))
  (nm:derives G (Le n m)) (sm:derives G (Le s m)) (um:derives G (Le u m))
  (tm:derives G (Le t m)) (vm:derives G (Le v m))
  (left:derives G (cut I N C T n u0 s0 x0 u s x)) (right:derives G (cut I N C T n v0 t0 y0 v t y))
  (bodies:derives G (path S H (Succ n) eb s t)) (args:derives G (path S H n eu u v)) :
  derives G (path V K n V x y).
Proof.
  eapply PassErasure.families;[exact src|exact abs|exact app|exact dst|exact raw_model|exact reserve|exact abs_room|
    exact ar|exact app_room|exact grow|exact room|exact sb|exact su|exact fn|exact sv| | |exact bodies|exact args].
  - exact (local_row G I N C T W R m n u0 s0 x0 u s x coded orig raw_model paid su sb nm um sm left).
  - pose (bb:=and_right _ _ _ (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode W R n dummy t raw_model fn)).
    exact (local_row G I N C T W R m n v0 t0 y0 v t y coded orig raw_model paid sv bb nm vm tm right).
Qed.
Print Assumptions fired.
Print Assumptions classifier.
