(** Keep the physical body certificate in the usual seven-register packet
    and record its equality to the prescribed key inside the same witness. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptDegreeDescent Require Import StayedLambda.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingViews GradeInduction.
From ManuscriptPassLabels Require Import CertificateLabels.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptConvertedOperator Require Path.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation L := and_left.
Local Abbreviation R := and_right.

Definition stored e c T B i j p x y q k:=
 And(Path.stored e c T B i j p x y q)(And(Eq p k)(Le q c)).
Definition template:=stored(fun n=>Var(10+n))(Var 7)(Var 8)
 (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)(Var 9).
Definition packet e c T k:=RoundLogic.locals 7(e 0)template[c;T;k]e.
Lemma fields e c T B i j p x y q k:
 RoundLogic.call template[B;i;j;p;x;y;q;c;T;k]e=stored e c T B i j p x y q k.
Proof. unfold RoundLogic.call,template,stored;cbn [subst_formula];rewrite Path.stored_sub;reflexivity. Qed.
Lemma packet_ren e c T k f:rename_formula f(packet e c T k)=packet(act f e)(rn f c)(rn f T)(rn f k).
Proof. unfold packet;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma packet_sub e c T k f:subst_formula f(packet e c T k)=packet(RoundLogic.mapped(st f)e)(st f c)(st f T)(st f k).
Proof. unfold packet;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma small e c T k:bounded(packet e c T k).
Proof.
 apply RoundLogic.locals_bounded;unfold template,stored,Path.stored,Path.evidence,Path.origin,Body.stored,numbers,paired.
 repeat first[apply bounded_or|apply bounded_and|apply fact_bounded|constructor].
Qed.
Lemma put G e c T B i j p x y q k (body:derives G(Body.stored e c B i j p))
 (ib:derives G(Le i(e 0)))(xb:derives G(Le x(e 0)))(yb:derives G(Le y(e 0)))
 (qb:derives G(Le q(e 0)))(eqn:derives G(Path.evidence e c B T x y q))
 (src:derives G(Path.origin e c B T))(pin:derives G(Eq p k))(cheap:derives G(Le q c)):derives G(packet e c T k).
Proof.
 pose(row:=L _ _ _(R _ _ _(R _ _ _ body))).
 eapply(RoundLogic.introduce G 7 _ template _ _ (fun n=>nth n[B;i;j;p;x;y;q]Zero)).
 - intros [|[|[|[|[|[|[|idx]]]]]]] lim;try lia;first[exact ib|exact xb|exact yb|exact qb|
     exact(Workspace.field _ _ _ _ _ 5 row)|exact(Workspace.field _ _ _ _ _ 6 row)|exact(Workspace.field _ _ _ _ _ 3 row)].
 - change(derives G(RoundLogic.call template[B;i;j;p;x;y;q;c;T;k]e));rewrite fields.
   exact(and_intro _ _ _ (and_intro _ _ _ body(and_intro _ _ _ eqn src))(and_intro _ _ _ pin cheap)).
Qed.
Lemma read_priced G e c T k Z (has:derives G(packet e c T k))
 (use:forall J f,TypingViews.moves G J f->forall w:env,
  (forall n,n<7->derives J(Le(w n)(rn f(e 0))))->
  derives J(Path.stored(act f e)(rn f c)(rn f T)(w 0)(w 1)(w 2)(w 3)(w 4)(w 5)(w 6))->
  derives J(Eq(w 3)(rn f k))->derives J(Le(w 6)(rn f c))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(RoundLogic.eliminate _ 7 _ template _ _ _ has);intros J f m w bs row.
 cbn [RoundLogic.front seq map List.app]in row;rewrite fields in row.
 exact(use J f m w bs(L _ _ _ row)(L _ _ _(R _ _ _ row))(R _ _ _(R _ _ _ row))).
Qed.
Lemma read G e c T k Z (has:derives G(packet e c T k))
 (use:forall J f,TypingViews.moves G J f->forall w:env,
  (forall n,n<7->derives J(Le(w n)(rn f(e 0))))->
  derives J(Path.stored(act f e)(rn f c)(rn f T)(w 0)(w 1)(w 2)(w 3)(w 4)(w 5)(w 6))->
  derives J(Eq(w 3)(rn f k))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(read_priced _ _ _ _ _ _ has);intros J f m w bs row pin _;exact(use J f m w bs row pin). Qed.
Theorem abstraction G e c T B i j p k
 (data:derives G(And(Le i(e 0))(And(Eq(Path.principal e B)T)(Body.stored e c B i j p))))
 (pin:derives G(Eq p k)):derives G(packet e c T k).
Proof.
 pose(eq:=L _ _ _(R _ _ _ data)).
 exact(put G e c T B i j p Zero Zero Zero k(R _ _ _(R _ _ _ data))(L _ _ _ data)
  (zero _ _)(zero _ _)(zero _ _)(or_left _ _ _ eq)(or_left _ _ _ eq)pin(zero _ _)).
Qed.
Print Assumptions small.
Print Assumptions read_priced.
Print Assumptions abstraction.
