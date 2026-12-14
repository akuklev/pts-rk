(** Physical rule 14 when the domain is a sort and the family is #0. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredCongruence Require Input Selected Join Bank Board Rows.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticArgumentPruning ArithmeticReadbackSortGrade ArithmeticSourceModelWitnesses ArithmeticHereditaryNormalSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation px:=Workspace.price.
Lemma floor G lo out (room:derives G(Le(ArithmeticTermTowerBounds.iterate 2442 lo)out)):
 derives G(Le(Bank.bill(px lo))out).
Proof.
 eapply transitive;[apply Bank.fees|]. unfold Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[|exact room];apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Lemma sort_number G W R n g Z (raw:derives G(model W R(Succ W)))(sc:derives G(fact R(Succ W)Scope[n;U g]))
 (use:forall J f j,mv G J f->derives J(fact(rn f R)(Succ(rn f W))Natural[rn f g;j])->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(par:=ArithmeticHereditaryNormalSetup.HereditaryNormalParameters W Zero Zero Zero R Zero Zero Zero).
 pose(number:=ArithmeticReadbackSortGrade.scoped G par n g raw sc).
 eapply ex_elim;[exact number|]. eapply(use _ S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right;apply here].
Qed.
Theorem from_ticket G W R lo out a p r g (D:Input.data G W R lo out a p r)
 (sort:derives G(Eq(a 4)(U g)))(family:derives G(Eq(a 5)Selected.fresh)):
 derives G(Input.result out a p r).
Proof.
 pose(sc:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)sort(ManuscriptMeasuredCongruence.Rows.domain _ _ _ _ (Input.guard D))).
 eapply(sort_number G W R(a 2)g _ (Input.raw D)sc);intros J f j m num;rewrite Input.result_ren.
 pose(d:=Input.move _ _ _ _ _ _ _ _ _ _ m D).
 pose(room:=and_left _ _ _(and_right _ _ _(Input.ticket d))).
 pose proof(m _ sort)as gs;cbn [rename_formula]in gs;rewrite ArithmeticArgumentPruning.unary_rename in gs.
 pose proof(m _ family)as bs;change(derives J(Eq(rn f(a 5))Selected.fresh))in bs.
 eapply(Board.allocate J (px(rn f lo))(rn f out) _ (floor _ _ _ room)).
 intros K l next e board;rewrite Input.result_ren.
 pose(physical:=Input.move _ _ _ _ _ _ _ _ _ _ next d).
 pose proof(next _ num)as idx;rewrite fact_rename in idx.
 pose proof(next _ gs)as domain;cbn [rename_formula]in domain;rewrite ArithmeticArgumentPruning.unary_rename in domain.
 assert(same:derives K(Le(px(rn l(rn f lo)))(rn l(px(rn f lo))))).
 { unfold Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename;apply reflexive. }
 exact(Selected.at_number (Input.raw physical)(Input.tree physical)(Input.guard physical)(Input.ticket physical)
  board same domain(next _ bs)idx).
Qed.
Print Assumptions from_ticket.
