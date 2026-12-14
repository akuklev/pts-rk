(** Inspect the actual principal body of a firing application.  Return a
    certificate in the pass tables for each completed case.  For a remaining
    case, retain its typed body and operand, physical opcode and strict descent. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPricedDiagnostic Require Diagnostic Rows.
From ManuscriptPricedGeneration Require Result.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedFire Require Frame Exposure Selected Classify.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Local Abbreviation le G n m := (derives G(Le n m)).
Definition at_width W (e a t:env):=Or(AtApplication.result e a (t 6)(t 7))
 (Diagnostic.result W(a 0)(a 1)(a 2)(t 2)(t 4)(t 5)(a 12)(t 11)).
Definition result (e a t:env):=at_width(Exposure.width e a)e a t.
Lemma at_ren W e a t f:rename_formula f(at_width W e a t)=at_width(rn f W)(act f e)(act f a)(act f t).
Proof. unfold at_width;cbn [rename_formula];rewrite AtApplication.result_ren,Diagnostic.result_ren;reflexivity. Qed.
Lemma result_ren e a t f:rename_formula f(result e a t)=result(act f e)(act f a)(act f t).
Proof. unfold result;rewrite at_ren,Exposure.width_ren;reflexivity. Qed.
Definition kind c:=match c with
 | Classify.abstraction=>Rows.abstraction | Classify.application=>Rows.application
 | Classify.conversion=>Rows.conversion end.
Lemma opcode c:Rows.opcode_of(kind c)=Classify.tag c.
Proof. destruct c;reflexivity. Qed.
Local Ltac part h i :=
 lazymatch i with O=>exact(and_left _ _ _ h)
 | S ?k=>let tail:=constr:(and_right _ _ _ h) in part tail k end.

Lemma diagnose G e a t d W P H K v c tail
 (head:Exposure.exposed G t d)(world:Receiver.worlds G W P H K)
 (rp:le G P(Supply.price W))(hp:le G H(Supply.price W))(kp:le G K(Supply.price W))
 (p:derives G(Selected.packet e a t d W H K v))
 (node:derives G(Eq(v 3)(unary(Classify.tag c)tail))):
 derives G(Diagnostic.result W(a 0)(a 1)(a 2)(t 2)(t 4)(t 5)(a 12)(t 11)).
Proof.
 eapply(Diagnostic.put G W(a 0)(a 1)(a 2)(t 2)(t 4)(t 5)(a 12)(t 11)
 P H K(d 0)(d 1)(d 4)(v 0)(v 1)(v 2)(v 3)(Selected.argkey a t d v)tail(kind c)
 world rp hp kp (Exposure.full head)).
 - part p 0.
 - part p 1.
 - part p 5.
 - part p 6.
 - rewrite opcode;exact node.
Qed.

Lemma at_rows G e a t d W P H K v (s:ManuscriptPricedFire.Frame.input G e a t)(head:Exposure.exposed G t d)
 (world:Receiver.worlds G W P H K)(rp:le G P(Supply.price W))(hp:le G H(Supply.price W))(kp:le G K(Supply.price W))
 (p:derives G(Selected.packet e a t d W H K v)):derives G(at_width W e a t).
Proof.
 pose(body:=and_left _ _ _ (Selected.body _ _ _ _ _ _ _ _ _ p)).
 eapply(Classify.inspect G W P W H (Succ(a 0))(TypingProgram.extend(a 1)(d 0))
  (TypingProgram.extend(a 2)(v 1))(v 3)(d 1)(v 0)(v 2) _ (Models.six world)body).
 all:intros J f m c tail node;rewrite at_ren;
 pose proof(m _ p)as got;rewrite Selected.packet_ren in got;
 pose(dst:=Models.move _ _ _ _ _ _ _ _ _ m world);
 pose(view:=Exposure.move _ _ _ _ _ m head).
 - apply or_left;exact(Selected.leaf _ _ _ _ _ _ _ _ _ _ c tail (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m s)view dst got node).
 - apply or_right;eapply diagnose;[exact view|exact dst|exact(m _ rp)|exact(m _ hp)|exact(m _ kp)|exact got|exact node].
Qed.

Lemma in_world G e a t d W P H K (s:ManuscriptPricedFire.Frame.input G e a t)(head:Exposure.exposed G t d)
 (world:Receiver.worlds G W P H K)(rp:le G P(Supply.price W))(hp:le G H(Supply.price W))(kp:le G K(Supply.price W))
 (room:le G(Exposure.width e a)W):derives G(at_width W e a t).
Proof.
 pose(got:=Exposure.received _ _ _ _ _ _ _ _ _ s head world room).
 eapply(ManuscriptPricedGeneration.Result.read _ _ _ _ _ _ _ _ _ got).
 intros J f m v p;rewrite at_ren.
 eapply(at_rows J(act f e)(act f a)(act f t)(act f d)(rn f W)(rn f P)(rn f H)(rn f K)v
  (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m s)(Exposure.move _ _ _ _ _ m head)
  (Models.move _ _ _ _ _ _ _ _ _ m world)(m _ rp)(m _ hp)(m _ kp)).
 exact p.
Qed.

Theorem from_head G e a t d (s:ManuscriptPricedFire.Frame.input G e a t)(head:Exposure.exposed G t d):derives G(result e a t).
Proof.
 eapply(Receiver.allocate G(Exposure.width e a));intros J f m P H K rp hp kp world.
 rewrite result_ren;unfold result;rewrite Exposure.width_ren in rp,hp,kp,world.
 eapply in_world;[exact(ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m s)|exact(Exposure.move _ _ _ _ _ m head)|
 exact world|exact rp|exact hp|exact kp|apply reflexive].
Qed.
Theorem from_hit G e a t (s:ManuscriptPricedFire.Frame.input G e a t):derives G(result e a t).
Proof.
 eapply(Exposure.open_site _ _ _ _ _ s);intros J f m d head;rewrite result_ren.
 exact(from_head _ _ _ _ _ (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m s) head).
Qed.
Print Assumptions from_hit.
