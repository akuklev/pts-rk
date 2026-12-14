(** At a selected-variable hit the original operand proof also types the
    actual residual at the caller's codomain grade. Neither the operator nor
    its body needs a principal typing certificate. *)
From Stdlib Require Import List.
From ManuscriptFiringDomain Require Endpoint Newest.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPositiveDescent Require HeadGrade TypedCap.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassPreservation Require Firing.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionVariableValues ArithmeticArgumentPruning ArithmeticFactTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right. Local Abbreviation rn:=rename_term.
Theorem contract G TV H W R0 LV K V P n D E rank A index ca cb ac dc C B key arg u v x y i j degree
 (m:derives G(TypingProgram.model TV R0(Succ W)H))(labels:derives G(CertificateLabels.model LV K))
 (raw:derives G(model W R0(Succ W)))(pass:derives G(DegreeProgram.table V W R0 P))
 (num:derives G(fact R0(Succ W)Natural[index;Zero]))
 (fn:derives G(CertificateLabels.paired LV K TV H n D E key(lam A(var index))(lam(SubjectTags.grades ca cb)(var index))(prod ac dc C B)rank))
 (operand:derives G(CertificateLabels.paired LV K TV H n D E arg u v C i))
 (dom:derives G(fact R0(Succ W)Natural[ac;i]))(cod:derives G(fact R0(Succ W)Natural[dc;j]))
 (hit:derives G(DegreeProgram.link V P degree (lam A(var index))(lam(SubjectTags.grades ca cb)(var index))u v x y(Succ Zero))):
 derives G(CertificateLabels.paired LV K TV H n D E arg x y C j).
Proof.
 pose(out:=ManuscriptPassPreservation.Firing.fired _ _ _ _ _ _ _ _ _ _ _ _ _ _ pass hit).
 pose(ux:=ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ raw num (L _ _ _ out)).
 pose(vy:=ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ raw num (R _ _ _ out)).
 pose(e:=Body.params TV H W R0 LV K n D E rank A(var index)ca cb(var index)).
 assert(same:derives G(Eq i j)).
 { eapply(Endpoint.from_children G e key arg ac dc C B i j u v _ (and_intro _ _ _ m labels)raw fn operand dom cod).
   intros J f mv p q U H' K' bodyType gi gj child proj open0 dst lm body agreement di dj _.
   pose proof(mv _ m)as mt;rewrite model_ren in mt. pose proof(mv _ raw)as rr;rewrite model_rename in rr.
   pose proof(mv _ num)as nn;rewrite fact_rename in nn.
   pose proof(L _ _ _(R _ _ _(R _ _ _ body)))as bodyTyped.
   change(derives J(typed(rn f TV)(rn f H)(Succ(rn f n))(TypingProgram.extend(rn f D)(rn f A))
     (TypingProgram.extend(rn f E)gi)child(rn f(var index))bodyType gj))in bodyTyped.
   unfold var in bodyTyped;rewrite ArithmeticArgumentPruning.unary_rename in bodyTyped.
   pose(eq:=Newest.grade _ _ _ _ _ _ _ _ _ _ _ _ _ mt rr nn bodyTyped).
   exact(transitivity _ _ _ _ di(transitivity _ _ _ _(symmetry _ _ _ eq)(symmetry _ _ _ dj))). }
 apply and_intro;[|eapply two_equal;[apply eq_reflexivity|apply symmetry;exact vy|exact(R _ _ _ operand)]].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [n;D;E;arg;u;C;i]);[|exact(L _ _ _ operand)].
 repeat split;first[apply eq_reflexivity|apply symmetry;exact ux|exact same|exact tt].
Qed.
Print Assumptions contract.
