(** Install the tape's physical graph over its actual raw table and open
    the eleven square tables in the same continuation. *)
From ManuscriptCutOffset Require Bank Allocate Price.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftProgram ArithmeticCheckerFacts
 ArithmeticFiniteSetActions ArithmeticSourceModelWitnesses ArithmeticSelectedStampPrefixSupply ArithmeticTermTowerBounds
 ArithmeticEquality ArithmeticDomainSyntax ArithmeticLogicalDeductions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation moves:=ArithmeticSourceModelWitnesses.extends.
Definition bill W:=ArithmeticFiniteSetActions.capacity(Succ(Bank.images W)).
Lemma bill_ren W f:rn f(bill W)=bill(rn f W).
Proof. unfold bill,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite Allocate.images_ren;reflexivity. Qed.
Definition table W Q R T:=ArithmeticOffsetShiftProgram.model (Bank.images W) R (Succ Q) T (Succ(Bank.images W)).
Lemma table_ren W Q R T f:rename_formula f(table W Q R T)=table (rn f W)(rn f Q)(rn f R)(rn f T).
Proof. unfold table;rewrite ArithmeticOffsetShiftProgram.model_rename;cbn [rename_term];rewrite Allocate.images_ren;reflexivity. Qed.
Lemma physical G W Q R Z (use:forall J f,moves G J f->forall T,
 derives J(Le T(bill(rn f W)))->derives J(table(rn f W)(rn f Q)(rn f R)T)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact(ArithmeticOffsetShiftProgram.exists_model G(Bank.images W) R(Succ Q)(Succ(Bank.images W)))|].
 match goal with |-derives (?B::?K) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G B);
 pose proof(and_left _ _ _(here K B))as fee;pose proof(and_right _ _ _(here K B))as model end.
 match type of fee with derives ?J _=>change (derives J (Le(Var 0)(rn S(bill W)))) in fee end;rewrite bill_ren in fee.
 unfold shift_term in model;cbn [rename_term] in model;rewrite Allocate.images_ren in model.
 exact(use _ S mv (Var 0) fee model).
Qed.
Theorem both G W Q R Z (dst:derives G(model Q R(Succ Q)))(space:derives G(Le(Bank.receiver W)Q))
 (use:forall J f,moves G J f->forall v T,
 derives J(ArithmeticOffsetSubstitutionSetup.conditions(Bank.instance(rn f W)(rn f Q)(rn f R)v))->
 derives J(Le T(bill(rn f W)))->derives J(table(rn f W)(rn f Q)(rn f R)T)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(physical G W Q R Z);intros J f m T fee graph.
 pose proof(m _ dst)as d;rewrite model_rename in d.
 pose proof(m _ space)as s;cbn [rename_formula] in s;rewrite Allocate.receiver_ren in s.
 eapply(Allocate.with_bank J(rn f W)(rn f Q)(rn f R)_ d s);intros I g q v bank.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(q _ fee)as paid;cbn [rename_formula] in paid;rewrite bill_ren in paid.
 pose proof(q _ graph)as tbl;rewrite table_ren in tbl.
 rewrite (ArithmeticEquality.rename_term_comp W g f) in bank,paid,tbl.
 rewrite (ArithmeticEquality.rename_term_comp Q g f),(ArithmeticEquality.rename_term_comp R g f) in bank,tbl.
 exact(use I (fun i=>g(f i))(ArithmeticSelectedStampPrefixSupply.compose _ _ _ _ _ m q)v(rn g T)bank paid tbl).
Qed.
Print Assumptions both.
