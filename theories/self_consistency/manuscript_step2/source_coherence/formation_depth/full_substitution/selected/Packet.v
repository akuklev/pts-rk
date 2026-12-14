(** One proof, its depth and its two actual tag wires at a selected variable. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram.
From ManuscriptFormationGraph Require CutState.
From ManuscriptShiftNodes Require Space.
From ManuscriptShiftSchema Require Schema.
From ManuscriptFullCutSyntax Require Bank.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation bound e := (Space.fields(e 1)(e 5)).
Definition rows (e:env) y k donor old cap (v:env) :=
 And (CutState.stored e y (v 0)(v 1))
 (And (Le(v 1)cap)
 (And (TagPackets.ready_formula(e 5)(e 22)(v 0)(v 2)(v 3))
 (And (Schema.edge e Zero k donor (v 2))
      (Bank.cut (e 25)(e 26) k (v 2) old (v 2))))).
Definition template := rows (fun i=>Var(9+i)) (Var 4)(Var 5)(Var 6)(Var 7)(Var 8) Var.
Definition result e y k donor old cap := locals 4 (bound e) template [y;k;donor;old;cap] e.
Lemma literal e y k donor old cap v :
 RoundLogic.call template(front 4 v++[y;k;donor;old;cap])e=rows e y k donor old cap v.
Proof.
 unfold RoundLogic.call,template,rows,Bank.cut,Schema.edge.
 cbn [subst_formula];rewrite CutState.stored_sub,TagPackets.formula_sub,ArithmeticOffsetShiftProgram.fact_subst,fact_subst;reflexivity.
Qed.
Lemma moved e y k donor old cap f:rename_formula f(result e y k donor old cap)=
 result(act f e)(rn f y)(rn f k)(rn f donor)(rn f old)(rn f cap).
Proof.
 unfold result;rewrite locals_ren;unfold Space.fields;cbn [rename_term];rewrite !TagPackets.ceiling_ren;reflexivity.
Qed.
Theorem put G e y k donor old cap q h full marks
 (stored:derives G(CutState.stored e y q h))(height:derives G(Le h cap))(room:derives G(Le cap(e 5)))
 (tag:derives G(TagPackets.ready_formula(e 5)(e 22)q full marks))
 (raised:derives G(Schema.edge e Zero k donor full))(cut:derives G(Bank.cut(e 25)(e 26)k full old full)):
 derives G(result e y k donor old cap).
Proof.
 set(v:=fun i=>nth i[q;h;full;marks] Zero).
 eapply(RoundLogic.introduce G 4 (bound e) template _ e v).
 - intros [|[|[|[|i]]]] hi;try lia;unfold v;cbn[nth].
   + exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(and_left _ _ _(and_right _ _ _ stored)))(Space.numeric _ _ _)).
   + exact(transitive _ _ _ _ height(transitive _ _ _ _ room(Space.numeric _ _ _))).
   + exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(and_left _ _ _ tag))(Space.target _ _ _)).
   + exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2(and_left _ _ _ tag))(Space.target _ _ _)).
 - rewrite literal;exact(and_intro _ _ _ stored(and_intro _ _ _ height(and_intro _ _ _ tag(and_intro _ _ _ raised cut)))).
Qed.
Theorem read G e y k donor old cap Z (got:derives G(result e y k donor old cap))
 (use:forall J f,mv G J f->forall v,derives J(rows(act f e)(rn f y)(rn f k)(rn f donor)(rn f old)(rn f cap)v)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(RoundLogic.eliminate _ 4 _ _ _ _ _ got);intros J f m v _ data;cbn[map]in data;rewrite literal in data;exact(use _ _ m _ data).
Qed.
