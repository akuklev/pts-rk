(** Compact the two Code rows and the signed proof from the same incoming
    equation. The original table width of that equation need not fit. *)
From Stdlib Require Import List Lia.
From ManuscriptHitCommon Require Edge.
From ManuscriptCompactGuards Require Guards.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation md W R := (model W R(Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).

Theorem at_receiver G W R V H B P T n s t
 (old:derives G(md W R))(source:derives G(six V H W R))(dst:derives G(md B P))(joint:derives G(six B T B P))
 (room:derives G(Le(Guards.width V)B))(row:derives G(Edge.path V H n s t)):derives G(Edge.path B T n s t).
Proof.
 eapply Edge.read;[exact row|];intros J f m x y e l r eqn;rewrite Edge.path_ren.
 pose proof(m _ old)as o;pose proof(m _ dst)as d;rewrite model_rename in o,d.
 pose proof(m _ source)as src;pose proof(m _ joint)as six';rewrite TypingViews.model_ren in src,six'.
 pose proof(m _ room)as fee;cbn [rename_formula] in fee;unfold Guards.width in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 pose(c:=fun n s w (h:derives J(Edge.code(rn f V)(rn f H)n s w))=>
  Guards.code J _ _ _ _ _ _ _ _ (rn f V)n s w o src d six' fee fee
   (Workspace.field _ _ _ _ _ 0 h)(Workspace.field _ _ _ _ _ 1 h)h).
 apply(Edge.put J _ _ _ _ _ x y e (c _ _ _ l)(c _ _ _ r)).
 exact(Guards.signed J _ _ _ _ _ _ _ _ (rn f V) _ _ _ _ o src d six' fee fee
  (Workspace.field _ _ _ _ _ 0 eqn)(Workspace.field _ _ _ _ _ 1 eqn)eqn).
Qed.
Print Assumptions at_receiver.

From AgreementIntegration Require AgreementRebase.
Theorem by_inclusion G W R V H B P T n s t
 (old:derives G(md W R))(source:derives G(six V H W R))(dst:derives G(md B P))(joint:derives G(six B T B P))
 (wr:derives G(Le W B))(vr:derives G(Le V B))(row:derives G(Edge.path V H n s t)):derives G(Edge.path B T n s t).
Proof.
 eapply Edge.read;[exact row|];intros J f m x y e l r eqn;rewrite Edge.path_ren.
 pose proof(m _ old)as o;pose proof(m _ dst)as d;rewrite model_rename in o,d.
 pose proof(m _ source)as src;pose proof(m _ joint)as six';rewrite TypingViews.model_ren in src,six'.
 apply(Edge.put J _ _ _ _ _ x y e);
 eapply(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ o d(m _ wr)src six'(m _ vr));assumption.
Qed.
