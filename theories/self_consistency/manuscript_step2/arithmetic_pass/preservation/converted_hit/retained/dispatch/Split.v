(** Split at the generated physical body key, before binding the failure
    witnesses. All tests are in the object calculus. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticPairDeductions ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptFiringDomain Require Firing.
From ManuscriptPricedDiagnostic Require Rows.
From ManuscriptPricedGeneration Require Result.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedFire Require Frame Exposure Selected Classify.
From ManuscriptPricedOutcome Require Outcome.
From ManuscriptPricedFireClosed Require Matrix.
From ManuscriptRetainedDispatch Require Residual.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation frame:=ManuscriptPricedFire.Frame.input.
Local Ltac part h i:=lazymatch i with O=>exact(and_left _ _ _ h)
 | S ?k=>let tail:=constr:(and_right _ _ _ h)in part tail k end.
Section Test.
Variable test:term->formula.
Definition at_width W(e a t:env):=Or(AtApplication.result e a(t 6)(t 7))
 (Residual.result test W(a 0)(a 1)(a 2)(t 2)(t 4)(t 5)(a 12)(t 11)).
Definition result(e a t:env):=at_width(Exposure.width e a)e a t.
Lemma at_ren W e a t f:rename_formula f(at_width W e a t)=at_width(rn f W)(act f e)(act f a)(act f t).
Proof. unfold at_width;cbn [rename_formula];rewrite AtApplication.result_ren,Residual.result_ren;reflexivity. Qed.
Lemma result_ren e a t f:rename_formula f(result e a t)=result(act f e)(act f a)(act f t).
Proof. unfold result;rewrite at_ren,Exposure.width_ren;reflexivity. Qed.
Hypothesis action:forall x s,subst_formula s(test x)=test(subst_term s x).
Hypothesis accept:forall G e a t d W P H K v,frame G e a t->Exposure.exposed G t d->
 Receiver.worlds G W P H K->derives G(Selected.packet e a t d W H K v)->
 derives G(test(v 3))->derives G(AtApplication.result e a(t 6)(t 7)).
Lemma diagnose G e a t d W P H K v c tail
 (head:Exposure.exposed G t d)(world:Receiver.worlds G W P H K)
 (rp:le G P(Supply.price W))(hp:le G H(Supply.price W))(kp:le G K(Supply.price W))
 (data:derives G(Selected.packet e a t d W H K v))(node:derives G(Eq(v 3)(unary(Classify.tag c)tail)))
 (bad:derives G(Not(test(v 3)))):
 derives G(Residual.result test W(a 0)(a 1)(a 2)(t 2)(t 4)(t 5)(a 12)(t 11)).
Proof.
 pose(body:=Selected.body _ _ _ _ _ _ _ _ _ data).
 pose(key:=Workspace.field _ _ _ _ _ 3(and_left _ _ _ body)).
 assert(tfit:le G tail W).
 { eapply transitive with(t:=unary(Classify.tag c)tail);[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
   exact(left_equality _ _ _ _ node key). }
 pose(vv:=Rows.witnesses P H K(d 0)(d 1)(d 4)(v 0)(v 1)(v 3)(Selected.argkey a t d v)tail).
 apply(Residual.put test action _ _ _ _ _ _ _ _ _ _ vv);[|exact bad].
 constructor;first[exact world|exact rp|exact hp|exact kp|exact(Exposure.full head)|exact tfit|
   exact(and_left _ _ _(and_right _ _ _ data))|solve[part data 6]|
   solve[eapply(Rows.tag _ (Outcome.kind c));rewrite Outcome.opcode;exact node]|idtac].
 eapply Firing.grade;[apply ArithmeticEquality.symmetry;part data 5|exact body].
Qed.
Lemma known G e a t d W P H K v c tail
 (s:frame G e a t)(head:Exposure.exposed G t d)(world:Receiver.worlds G W P H K)
 (rp:le G P(Supply.price W))(hp:le G H(Supply.price W))(kp:le G K(Supply.price W))
 (data:derives G(Selected.packet e a t d W H K v))(node:derives G(Eq(v 3)(unary(Classify.tag c)tail))):
 derives G(at_width W e a t).
Proof.
 pose(A:=test(v 3));eapply or_elim;[exact(classical G A)| |].
 - apply or_left;eapply (accept _ e a t d W P H K v).
   + exact(Matrix.unpack _ _ _ _(under _ _ _ (Matrix.pack _ _ _ _ s))).
   + destruct head;constructor;apply under;assumption.
   + destruct world;constructor;apply under;assumption.
   + exact(under _ _ _ data).
   + apply here.
 - apply or_right;eapply(diagnose _ e a t d W P H K v c tail).
   + destruct head;constructor;apply under;assumption.
   + destruct world;constructor;apply under;assumption.
   + exact(under _ _ _ rp).
   + exact(under _ _ _ hp).
   + exact(under _ _ _ kp).
   + exact(under _ _ _ data).
   + exact(under _ _ _ node).
   + apply here.
Qed.
Lemma at_rows G e a t d W P H K v (s:frame G e a t)(head:Exposure.exposed G t d)
 (world:Receiver.worlds G W P H K)(rp:le G P(Supply.price W))(hp:le G H(Supply.price W))(kp:le G K(Supply.price W))
 (data:derives G(Selected.packet e a t d W H K v)):derives G(at_width W e a t).
Proof.
 pose(body:=and_left _ _ _ (Selected.body _ _ _ _ _ _ _ _ _ data)).
 eapply(Classify.inspect G W P W H (Succ(a 0))(TypingProgram.extend(a 1)(d 0))
  (TypingProgram.extend(a 2)(v 1))(v 3)(d 1)(v 0)(v 2) _ (Models.six world)body).
 all:intros J f m c tail node;rewrite at_ren;pose proof(m _ data)as got;rewrite Selected.packet_ren in got;
 pose(dst:=Models.move _ _ _ _ _ _ _ _ _ m world);pose(view:=Exposure.move _ _ _ _ _ m head);
 pose(site:=ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m s).
 - apply or_left;exact(Selected.leaf _ _ _ _ _ _ _ _ _ _ c tail site view dst got node).
 - exact(known _ _ _ _ _ _ _ _ _ _ c tail site view dst(m _ rp)(m _ hp)(m _ kp)got node).
Qed.
Lemma in_world G e a t d W P H K (s:frame G e a t)(head:Exposure.exposed G t d)
 (world:Receiver.worlds G W P H K)(rp:le G P(Supply.price W))(hp:le G H(Supply.price W))(kp:le G K(Supply.price W))
 (room:le G(Exposure.width e a)W):derives G(at_width W e a t).
Proof.
 pose(got:=Exposure.received _ _ _ _ _ _ _ _ _ s head world room).
 eapply(ManuscriptPricedGeneration.Result.read _ _ _ _ _ _ _ _ _ got).
 intros J f m v p;rewrite at_ren.
 exact(at_rows J(act f e)(act f a)(act f t)(act f d)(rn f W)(rn f P)(rn f H)(rn f K)v
  (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m s)(Exposure.move _ _ _ _ _ m head)
  (Models.move _ _ _ _ _ _ _ _ _ m world)(m _ rp)(m _ hp)(m _ kp)p).
Qed.
Lemma from_head G e a t d (s:frame G e a t)(head:Exposure.exposed G t d):derives G(result e a t).
Proof.
 eapply(Receiver.allocate G(Exposure.width e a));intros J f m P H K rp hp kp world.
 rewrite result_ren;unfold result;rewrite Exposure.width_ren in rp,hp,kp,world.
 eapply in_world;[exact(ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m s)|exact(Exposure.move _ _ _ _ _ m head)|
 exact world|exact rp|exact hp|exact kp|apply reflexive].
Qed.
Theorem from_hit G e a t(s:frame G e a t):derives G(result e a t).
Proof. eapply(Exposure.open_site _ _ _ _ _ s);intros J f m d head;rewrite result_ren.
 exact(from_head _ _ _ _ _(ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m s)head). Qed.
End Test.
Print Assumptions from_hit.
