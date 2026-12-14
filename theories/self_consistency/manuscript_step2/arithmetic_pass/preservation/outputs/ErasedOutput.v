(** Identify the erased substitution selected by Code with the endpoint
    carried by the physical pass. The two full classifiers may be distinct. *)
From ManuscriptErasureSubstitute Require Answer.
From ManuscriptPassJoins Require Import PassErasure BetaJoin.
From ManuscriptSourceSix Require Import ChurchCongruence.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews ErasureFunction.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R (Succ W) H).
Local Abbreviation sc W R n t := (fact R (Succ W) Scope [n;t]).
Local Abbreviation sub W R k u b x := (fact R (Succ W) Substitute [k;u;b;x]).
Local Abbreviation rn := rename_term.

Theorem selected G W R V H n k u b t y
  (raw_model:derives G (raw W R)) (joint:derives G (six V H W R))
  (computed:derives G (Answer.result W R V H n k u b t))
  (output:derives G (erases V H n t y)) : derives G (sub W R k u b y).
Proof.
  eapply (Answer.read _ _ _ _ _ _ _ _ _ _ _ computed).
  intros J f z mv physical coded;rewrite fact_rename;cbn [map rename_term].
  pose proof (mv _ joint) as m;rewrite model_ren in m.
  pose proof (mv _ raw_model) as r;rewrite model_rename in r.
  pose proof (mv _ output) as out;rewrite erases_ren in out.
  pose (same:=ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ m r coded out).
  eapply (ArithmeticFactTransport.transport _ _ _ _ [rn f k;rn f u;rn f b;z]);
    [exact (eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(same,tt))))|exact physical].
Qed.

Theorem fired G S H P L V K W R n ef eu f u b v t y
  (src:derives G (six S H W R)) (app:derives G (six P L W R)) (dst:derives G (six V K W R))
  (raw_model:derives G (raw W R)) (ar:derives G (Le (Receiver.raw_width S) W))
  (app_room:derives G (Le (Receiver.width S) P)) (grow:derives G (Le P V))
  (room:derives G (Le (BetaJoin.limit (Add W P)) V))
  (initial_arg:derives G (sc W R n u)) (fn:derives G (sc W R n (lam dummy b)))
  (arg:derives G (sc W R n v)) (output:derives G (erases S H n t y))
  (computed:derives G (Answer.result W R S H n Zero v b t))
  (operator:derives G (path S H n ef f (lam dummy b))) (operand:derives G (path S H n eu u v)) :
  derives G (path V K n V (ap f u) y).
Proof.
  exact (PassErasure.fire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src app dst raw_model ar app_room grow room
    initial_arg fn arg (selected _ _ _ _ _ _ _ _ _ _ _ raw_model src computed output) operator operand).
Qed.

Theorem classifier G S H A O P L V K W R n eb eu s t u v full_left full_right x y
  (src:derives G (six S H W R)) (abs:derives G (six A O W R))
  (app:derives G (six P L W R)) (dst:derives G (six V K W R)) (raw_model:derives G (raw W R))
  (reserve:derives G (Le (SignedApplication.base S dummy) W))
  (abs_room:derives G (Le (ChurchCongruence.shell S dummy) A))
  (ar:derives G (Le (Receiver.raw_width A) W)) (app_room:derives G (Le (Receiver.width A) P))
  (grow:derives G (Le P V)) (room:derives G (Le (BetaJoin.limit (Add W P)) V))
  (sb:derives G (sc W R (Succ n) s)) (su:derives G (sc W R n u))
  (fn:derives G (sc W R n (lam dummy t))) (sv:derives G (sc W R n v))
  (lx:derives G (erases S H n full_left x)) (ry:derives G (erases S H n full_right y))
  (left:derives G (Answer.result W R S H n Zero u s full_left))
  (right:derives G (Answer.result W R S H n Zero v t full_right))
  (bodies:derives G (path S H (Succ n) eb s t)) (args:derives G (path S H n eu u v)) :
  derives G (path V K n V x y).
Proof.
  eapply PassErasure.families;[exact src|exact abs|exact app|exact dst|exact raw_model|
    exact reserve|exact abs_room|exact ar|exact app_room|exact grow|exact room|exact sb|exact su|exact fn|exact sv|
    exact (selected _ _ _ _ _ _ _ _ _ _ _ raw_model src left lx)|
    exact (selected _ _ _ _ _ _ _ _ _ _ _ raw_model src right ry)|exact bodies|exact args].
Qed.
Print Assumptions fired.
Print Assumptions classifier.
