From Equations Require Import Equations.
From Pi1Limits Require Export FixedDegreeAdmitSelect FixedDegreeAdmitCancel.
Local Abbreviation qt := AgreementNames.quoted_term.
Lemma below {n}(t:Term nat n):forall m (rho:Fin n->Fin m) k u,
 (forall i,fin_number(rho i)=fin_number i /\ fin_number i<k) ->
 image(rename rho t)k u=qt t.
Proof.
 induction t as [n a|n a ia b ib|n v|n a ia b ib|n a ia b ib];intros m rho k u H;cbn [rename image].
 - reflexivity.
 - rewrite ia by exact H;rewrite ib;[reflexivity|].
   intro v;dependent elimination v;[split;[reflexivity|cbn;lia]|cbn [weak fin_match fin_number eq_rect];match goal with |- context[fin_number (rho ?w)] => destruct(H w) end;split;lia].
 - destruct(H v)as [eq bound];rewrite eq;destruct Nat.eqb eqn:e;[apply PeanoNat.Nat.eqb_eq in e;lia|reflexivity].
 - rewrite ia by exact H;rewrite ib;[reflexivity|].
   intro v;dependent elimination v;[split;[reflexivity|cbn;lia]|cbn [weak fin_match fin_number eq_rect];match goal with |- context[fin_number (rho ?w)] => destruct(H w) end;split;lia].
 - rewrite ia,ib by exact H;reflexivity.
Qed.
Definition guard P x:=TypingProgram.ap P x.
Definition target P s x:=TypingProgram.prod(nc 12)(nc 12)(guard P x)(guard P(TypingProgram.ap s x)).
Lemma head_image P s x:image(PassMachine.full(outer P s))0 x=target(SixCode.wire P)(SixCode.wire s)x.
Proof.
 unfold outer,FixedDegreeAdmitStock.up;cbn [ren PassMachine.full PassMachine.tags image].
 rewrite !full_ren;cbn [rename image];rewrite !Syntax.rename_comp.
 repeat (rewrite below by (intros i;inversion i)).
 reflexivity.
Qed.
Print Assumptions head_image.
