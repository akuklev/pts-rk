(** Install the seven-step classifier equality generated from the same
    operand equality key and both exposed physical product formations. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredCongruence Require Bank Board Rows Children Join Input.
From ManuscriptEqualityFamily Require Physical Walk Guards.
From ManuscriptFormationGraph Require ProductRows CutState RuleGraph.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptMeasuredRules Require Ports.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionScope ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.application_eq.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation px:=Workspace.price.
Section WithFamily.
Context {G W R lo out a p r e z C S w Y}
 (I:Input.data G W R lo out a p r)(D:Board.world G e z out)
 (raw:derives G(model C S(Succ C)))(low:le G lo C)(space:le G(px C)z)
 (forms:derives G(ProductRows.data(Physical.params C S (e 3)(e 4)a p)w))
 (cut:derives G(Rows.sub C S(a 9)(a 5)Y)).
Theorem join:derives G(Input.result out a p r).
Proof.
 pose(fund:=Input.ticket I);pose(tab:=Board.tables D);pose(dim:=and_left _ _ _(and_right _ _ _ tab)).
 pose(wc:=transitive _ _ _ _(and_left _ _ _ fund)low).
 pose(pz:=transitive _ _ _ _(ArithmeticTermTowerBounds.monotone 256 _ _ _ low)space).
 pose(cz:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G C)space).
 pose(lz:=transitive _ _ _ _ low cz).
 pose(gd:=Carriers.guards G W R C S node a(Input.raw I)raw wc(Input.guard I)).
 pose(F:=ManuscriptEqualityFamily.Physical.inputs raw gd forms cut).
 destruct F as [nd ctx next scA scB u u' alpha grade left right].
 pose(cap:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(Input.tree I))(transitive _ _ _ _ wc(transitive _ _ _ _ cz(Board.clock D)))).
 pose(inc:=Board.input _ _ _ _ D);pose(zq:=snd(fst inc)).
 assert(small:Bank.inputs G e lo)by(exact((transitive _ _ _ _ lz(fst(fst inc)),transitive _ _ _ _ lz zq),transitive _ _ _ _ lz(snd inc))).
 pose(op:=Children.operand_sides fund);pose(clock:=Children.slots G p r).
 pose(tfit:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _
   (ArithmeticCallBounds.forget_successor _ _ _(Children.height_room (Input.tree I)fund)))(snd(fst small))).
 pose(lo_u:=Bank.bring _ _ _ _ _ _ tab small(snd clock)tfit(and_left _ _ _ op)).
 pose(hi_u:=Bank.bring _ _ _ _ _ _ tab small(snd clock)tfit(and_right _ _ _ op)).
 pose(eq:=and_left _ _ _(Ports.child G W R lo out node a[p;r]1 eq_refl ltac:(cbn;lia)fund)).
 pose(joint:=ManuscriptEqualityFamily.Physical.at_rows raw dim gd forms cut e r tab
  (transitive _ _ _ _ space(Board.loc D))(reflexive _ _)cap
  (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wc(Input.raw I)raw eq)lo_u hi_u).
 pose(dst:=Board.raw _ _ _ _ D);pose(cq:=transitive _ _ _ _ cz zq).
 assert(syntax:le G(ArithmeticScopeCarrier.scope_limit C)(e 5)).
 { pose(b:=Workspace.pay G(ArithmeticScopeCarrier.scope_limit(Var 0))(fun _=>C)C ltac:(vm_compute;lia)(fun _=>reflexive _ _)).
   rewrite ArithmeticScopeCarrier.scope_limit_subst in b;exact(transitive _ _ _ _ b(transitive _ _ _ _ space zq)). }
 pose(old_arg:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ cq raw dst u).
 pose(new_arg:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ cq raw dst u').
 pose(L:=ArithmeticSubstitutionScope.scope_substitute G C(e 5)S(e 6)(a 2)Zero(a 8)(a 5)(a 10)syntax raw dst(zero _ _)scB old_arg left).
 pose(N:=ArithmeticSubstitutionScope.scope_substitute G C(e 5)S(e 6)(a 2)Zero(a 9)(a 5)Y syntax raw dst(zero _ _)scB new_arg right).
 exact(Join.finish (Input.raw I)(Input.tree I)(Input.guard I)fund D pz Y(w 3)(w 5)(Physical.height p r)
   (transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 cut)cz)
   (transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 grade)cz)(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 grade)cz)
   (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ cq raw dst cut)N L
   (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ cq raw dst grade)
   (Physical.min_height G p r)(Physical.paid G a p r)joint).
Qed.
End WithFamily.
Print Assumptions join.
