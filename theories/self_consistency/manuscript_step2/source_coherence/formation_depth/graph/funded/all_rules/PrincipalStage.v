(** Form the dependent result from a physical abstraction certificate.
    The operator and its family are inspected in the allocated depth model. *)
From Stdlib Require Import List.
From ManuscriptFormationOperator Require Application Physical Principal Tiles Staged Window Packet.
From ManuscriptFormationGraph Require RuleGraph CutWalk.
From ManuscriptFundedBoard Require Board.
From ManuscriptCutOffset Require Allocate.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptFundedAll Require Complete.
From ManuscriptFundedStructural Require Envelope.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticIteratedEnvironmentBounds ArithmeticTermTowerBounds
 ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticContextInsertionSyntax.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation tree W R p j := (fact R (Succ W) Tree [p;j]).

Definition operator (a:env) body regs cs := Principal.operator Zero Zero Zero Zero a body regs cs.
Definition key a body regs cs := Physical.stamp (operator a body regs cs).
Definition goal a body regs cs := Physical.label (operator a body regs cs).
Definition parent a body regs cs q := Application.code (Principal.site a body) (key a body regs cs) q.

Lemma key_ren a t regs cs f :
 rn f (key a t regs cs) = key (act f a) (rn f t) (rn f regs) (rn f cs).
Proof. unfold key,Physical.stamp,Physical.label;rewrite !ArithmeticCallSyntax.pair_rename,
 ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma goal_ren a t regs cs f :
 rn f (goal a t regs cs) = goal (act f a) (rn f t) (rn f regs) (rn f cs).
Proof. unfold goal,Physical.label;rewrite ArithmeticTypedSourceTreeViews.tj_rename,
 !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma parent_ren a t regs cs q f :
 rn f (parent a t regs cs q) = parent (act f a) (rn f t) (rn f regs) (rn f cs) (rn f q).
Proof. unfold parent;rewrite Application.code_ren,key_ren;reflexivity. Qed.

Theorem from_slots G W R a body regs cs q
 (x:=Principal.site a body) (p:=key a body regs cs) (c:=parent a body regs cs q)
 (raw:derives G(model W R(Succ W)))
 (guard:derives G(RuleGraph.guard W R RuleGraph.application x))
 (fn:derives G(tree W R p (goal a body regs cs)))
 (arg:derives G(tree W R q (tj(a 0)(a 1)(a 7)(a 4)))):
 derives G(ManuscriptFormationOperator.Packet.typed (StagePrice.cost W c) (a 0) (a 1) (a 8) c).
Proof.
 eapply(Tiles.open_tables G(Board.Q W c)(Board.V W c)(Board.U W)).
 intros J f move S H K smallS smallH tabs.
 unfold Board.U in tabs;rewrite Board.q_ren,Board.v_ren,Allocate.images_ren in tabs.
 rewrite Board.q_ren in smallS;rewrite Board.v_ren in smallH.
 pose(paid:=Tiles.ready J(rn f W)(rn f R)(rn f c)S H K tabs).
 pose(resources:=and_left _ _ _ paid).
 pose(bounds:=and_right _ _ _(and_right _ _ _ resources)).
 pose(wb:=ArithmeticTermTowerBounds.increasing 1024 J(rn f W)).
 pose(wq:=transitive _ _ _ _ wb(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 J(Board.b(rn f W)))(and_left _ _ _ bounds))).
 pose(qv:=ArithmeticTermTowerBounds.increasing 256 J(Board.Q(rn f W)(rn f c))).
 pose(vz:=Staged.store_floor J(Board.V(rn f W)(rn f c))).
 pose(sz:=transitive _ _ _ _ smallS(ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ qv)).
 pose proof(move _ guard)as gd;rewrite Envelope.guard_ren in gd.
 pose proof(move _ raw)as src;rewrite model_rename in src.
 pose proof(move _ fn)as op;rewrite fact_rename in op;cbn [map rename_term]in op;unfold p in op;rewrite key_ren,goal_ren in op.
 pose proof(move _ arg)as operand;rewrite fact_rename in operand;cbn [map rename_term]in operand;rewrite ArithmeticTypedSourceTreeViews.tj_rename in operand.
 rewrite ManuscriptFormationOperator.Packet.moved. unfold StagePrice.cost,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite Board.v_ren.
 eapply(Window.publish _ (rn f W) _ S _ H _ _ _ _ _ (and_left _ _ _ tabs)(and_left _ _ _(and_right _ _ _ tabs))
   (transitive _ _ _ _ wq(transitive _ _ _ _ qv vz))(transitive _ _ _ _ qv vz)sz vz smallH).
 unfold c in *;rewrite parent_ren in *.
 exact(Principal.application J _ _ _ H _ S _ _ K (act f a)(rn f body)(rn f regs)(rn f cs)(rn f q)
  Complete.remaining src resources (and_right _ _ _ paid) (and_right _ _ _(and_right _ _ _ tabs)) gd op operand).
Qed.
Print Assumptions from_slots.
