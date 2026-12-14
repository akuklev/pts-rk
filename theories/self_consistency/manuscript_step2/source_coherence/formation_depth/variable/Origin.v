(** The seven witnesses are the selected original proof, its depth code,
    context, declaration, sort code and the two decoded numerals. *)
From ManuscriptFundedWeakLookup Require Import Funds.
From ManuscriptCutOffset Require Price.
From ManuscriptFundedLookup Require Offsets.
From ManuscriptFormationHeight Require Original.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetLookupBudget ArithmeticOffsetShiftEnvelopes
 ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticSourceModelWitnesses ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation row W R:=(fact R(Succ W)). Local Abbreviation old p:=(row(p 0)(p 1)).
Local Abbreviation ext:=(binary GExtend). Local Abbreviation U:=(unary TSort).
Local Abbreviation P:=State.P.
Definition offset p k A X:=ArithmeticOffsetShiftProgram.fact(State.aux p 2)(Succ(Bank.images(p 0)))Zero k A X.
Definition data (p v:env) b m C i X:=ArithmeticClauseInvariant.formulas[
 Le(Succ(v 0))b;old p Natural[v 1;v 5];old p Context[v 5;v 2];old p Scope[v 5;v 3];old p Natural[v 4;v 6];
 old p Tree[v 0;tj(v 1)(v 2)(v 3)(U(v 4))];Eq m(Add(v 5)(Succ i));
 State.mapping p(v 2)C Zero(Succ i);offset p(Succ i)(v 3)X].
Definition template:=data(tailvars 12)Var(Var 7)(Var 8)(Var 9)(Var 10)(Var 11).
Definition has p b m C i X:=RoundLogic.locals 7(p 0)template[b;m;C;i;X]p.
Lemma data_sub p v b m C i X f:subst_formula f(data p v b m C i X)=
 data(mapped(st f)p)(mapped(st f)v)(st f b)(st f m)(st f C)(st f i)(st f X).
Proof. unfold data,offset;cbn [ArithmeticClauseInvariant.formulas subst_formula];rewrite !fact_subst,State.map_sub,ArithmeticOffsetShiftProgram.fact_subst.
 unfold Bank.images,Bank.source;cbn [subst_term];rewrite ArithmeticOffsetShiftEnvelopes.limit_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma literal p v b m C i X:RoundLogic.call template(RoundLogic.front 7 v++[b;m;C;i;X])p=data p v b m C i X.
Proof. unfold RoundLogic.call,template;rewrite data_sub;reflexivity. Qed.
Lemma has_ren p b m C i X f:rename_formula f(has p b m C i X)=has(act f p)(rn f b)(rn f m)(rn f C)(rn f i)(rn f X).
Proof. unfold has;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma has_sub p b m C i X f:subst_formula f(has p b m C i X)=has(mapped(st f)p)(st f b)(st f m)(st f C)(st f i)(st f X).
Proof. unfold has;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma small p b m C i X:bounded(has p b m C i X).
Proof. apply RoundLogic.locals_bounded;unfold template,data,offset;cbn [ArithmeticClauseInvariant.formulas];
 repeat first[apply State.map_sub|apply ArithmeticOffsetLookupSyntax.mapped_bounded|apply ArithmeticOffsetShiftProgram.fact_bounded|apply fact_bounded|constructor]. Qed.
Ltac field H n:=lazymatch n with 0=>exact(and_left _ _ _ H)|S ?k=>let tail:=constr:(and_right _ _ _ H)in field tail k end.
Theorem put G p v b m C i X (h:derives G(data p v b m C i X)):derives G(has p b m C i X).
Proof. eapply(RoundLogic.introduce G 7 _ _ _ _ v);[|rewrite literal;exact h].
 intros [|[|[|[|[|[|[|j]]]]]]] hi;try lia.
 all:first[exact(Workspace.field G _ _ Tree _ 0 ltac:(field h 5))|exact(Workspace.field G _ _ Natural _ 0 ltac:(field h 1))|
   exact(Workspace.field G _ _ Context _ 1 ltac:(field h 2))|exact(Workspace.field G _ _ Scope _ 1 ltac:(field h 3))|
   exact(Workspace.field G _ _ Natural _ 0 ltac:(field h 4))|exact(Workspace.field G _ _ Natural _ 1 ltac:(field h 1))|
   exact(Workspace.field G _ _ Natural _ 1 ltac:(field h 4))].
Qed.
Theorem read G p b m C i X Z (h:derives G(has p b m C i X))
 (use:forall J f,mv G J f->forall v,derives J(data(act f p)v(rn f b)(rn f m)(rn f C)(rn f i)(rn f X))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 7 _ _ _ _ _ h);intros J f mf v _ r;cbn [map]in r;rewrite literal in r;exact(use _ _ mf v r). Qed.
