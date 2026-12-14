(** Type the right application at the original left substitution and realize
    all three packet rows as trees in one original checker. *)
From SourceInduction Require Export ApplicationEqualityRows.
From CutTransform Require Import Projected.
From LocalLookup Require PassProductApp AppGuards ProjectionRows StoredRows LogWidth CallerEdge.
From SourcePackets Require Application.
From RetainedCut Require Family.
From TreePilot Require Complete Storage.
From OperandFrameWork Require Tables.
From BinderConstruction Require Induction.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation U := (unary TSort).
Local Abbreviation mem Q P := (Projected.member P (Succ Q)).
Local Abbreviation tree Q R c j := (fact R (Succ Q) Tree [c;j]).
Local Abbreviation V Q := (window14 Q Zero).
Local Abbreviation W Q := (window14 Q (Succ Zero)).

Lemma with_pair14 G X Z (use:forall J f S N, extends G J f ->
 derives J(model (rn f X) S (Succ(rn f X))) -> derives J(Projected.model (rn f X) S N) ->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply (at_model G X);intros J f S mf _ raw.
 eapply (Tables.projected J (rn f X) S);intros K h N mh pt _.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. moved mh raw r.
 rewrite rename_term_comp in pt,r. apply (use K _ (rn h S) N (chain _ _ _ _ _ mf mh) r pt).
Qed.
Lemma source_le G Q i : derives G(Le Q (window14 Q i)).
Proof. eapply transitive;[exact(ArithmeticTermTowerBounds.increasing 400 G Q)|apply window_floor]. Qed.
Lemma family_le G Q : derives G(Le(Family.price Q)(W Q)).
Proof.
 eapply transitive;[|apply window_floor].
 eapply transitive;[|eapply transitive;[apply Application.write_cost|apply ArithmeticTermTowerBounds.height_monotone;lia]].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply store_floor].
Qed.
Local Opaque LogWidth.wide Complete.carrier Family.price.
Lemma projected14 G Q R P S N T O z g
 (m:derives G(model Q R(Succ Q)))(p:derives G(Projected.model Q R P))
 (small:derives G(model (V Q) S (Succ(V Q))))(ps:derives G(Projected.model (V Q) S N))
 (large:derives G(model (W Q) T (Succ(W Q))))(pt:derives G(Projected.model (W Q) T O))
 (data:derives G(inputs14 Q R P z g)):
 derives G(And (mem (W Q) O (left14 z)) (mem (W Q) O (right14 z))).
Proof.
 pose proof(and_left _ _ _ data)as gd. pose proof(and_right _ _ _ data)as rows.
 unfold labels14 in rows;cbn [map ArithmeticClauseInvariant.formulas] in rows.
 pose(lo:=fun j=>ProjectionRows.transport G Q R P (V Q) S N j m p small ps (source_le G Q Zero)).
 pose(hi:=fun j=>ProjectionRows.transport G Q R P (W Q) T O j m p large pt (source_le G Q (Succ Zero))).
 apply and_intro.
 - eapply Projected.fire2;[exact pt|exact(left_rule14 _ _ _ _ _ _ m large gd)|apply hi;pull rows|apply hi;pull rows].
 - eapply (PassProductApp.retype G (base14 Q) Zero S N T O (z 0)(z 1)(z 2)(z 4)(z 5)(z 6)(z 8)(z 7)(z 9)(z 10)(U g));
   [apply base_floor|exact small|exact ps|exact large|exact pt| |apply lo;pull rows|apply lo;pull rows|
    exact(application_size _ _ _ _ gd)|exact(application_scope _ _ _ _ _ _ m large gd)|apply hi;pull rows|apply hi;pull rows|apply hi;pull rows].
   exact(and_left _ _ _ (copy_guards14 _ _ _ _ _ _ m small (source_le G Q Zero) gd)).
Qed.

Lemma seal14 G X R P c z g out
 (m:derives G(model X R(Succ X)))(pt:derives G(Projected.model X R P))
 (src:derives G(tree X R c (parent14 z)))
 (endpoints:derives G(And (mem X P (left14 z)) (mem X P (right14 z))))
 (sort:derives G(mem X P (tj (z 0)(z 1)(z 10)(U g))))
 (cost:derives G(Le(capacity(Complete.carrier X))out)):
 derives G(completed out c (parent14 z)).
Proof.
 eapply (at_model G (Complete.carrier X));intros J f S mf bound big. rewrite completed_ren.
 rewrite Complete.carrier_ren in big,bound. moved mf m sm. moved mf src root.
 pose proof(mf _ pt)as pp;rewrite Complete.projected_ren in pp.
 pose proof(mf _ cost)as room;change(derives J(Le(capacity(rn f(Complete.carrier X)))(rn f out))) in room.
 rewrite Complete.carrier_ren in room.
 pose(raw:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _) sm big root).
 eapply (from_decoded true _ _ S);[eapply transitive;[apply store_floor|exact room]|exact(transitive _ _ _ _ bound room)|exact room|exact big|exact raw|].
 eapply (actual_rows _ _ _ _ _ _ _ _ (rn f g)).
 all: lazymatch goal with |- derives _ (Induction.actual _ _ ?j) =>
   eapply (materialize _ _ _ _ _ j sm pp big);
   first [let h:=fresh in pose proof(mf _ (and_left _ _ _ endpoints))as h;rewrite Complete.member_ren in h;exact h|
          let h:=fresh in pose proof(mf _ (and_right _ _ _ endpoints))as h;rewrite Complete.member_ren in h;exact h|
          let h:=fresh in pose proof(mf _ sort)as h;rewrite Complete.member_ren in h;exact h]
 end.
Qed.

Lemma final_cost G Q : derives G(Le(capacity(Complete.carrier(W Q)))(it 795 Q)).
Proof. eapply transitive;[apply Storage.cost_table,window_cost|].
 rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.

Lemma with_windows14 G Q Z (use:forall J f S N T O, extends G J f ->
 derives J(model (V (rn f Q)) S (Succ(V (rn f Q)))) -> derives J(Projected.model (V (rn f Q)) S N) ->
 derives J(model (W (rn f Q)) T (Succ(W (rn f Q)))) -> derives J(Projected.model (W (rn f Q)) T O) ->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(with_pair14 G (V Q));intros J f S N mf mid ps;rewrite win_ren in mid,ps.
 eapply(with_pair14 J (W (rn f Q)));intros K h T O mh large pl.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. rewrite win_ren,rename_term_comp in large,pl.
 moved mh mid m. rewrite win_ren,rename_term_comp in m.
 pose proof(mh _ ps)as pp;rewrite Complete.projected_ren,win_ren,rename_term_comp in pp.
 exact(use K _ _ _ _ _ (chain _ _ _ _ _ mf mh) m pp large pl).
Qed.

Lemma paid14 G Q R P c z g grade out
 (m:derives G(model Q R(Succ Q)))(pt:derives G(Projected.model Q R P))
 (src:derives G(tree Q R c (parent14 z)))(data:derives G(inputs14 Q R P z g))
 (formation:derives G(CallerEdge.stored (Family.price Q)(tj (z 0)(z 1)(z 10)(U grade))))
 (cost:derives G(Le(it 795 Q)out)):derives G(completed out c (parent14 z)).
Proof.
 eapply(with_windows14 G Q);intros J f S N T O mv mid ps large pl;rewrite completed_ren.
 moved mv m sm. moved mv src root. moved mv cost bill.
 pose proof(mv _ pt)as pp;rewrite Complete.projected_ren in pp.
 pose proof(mv _ data)as dd;rewrite inputs14_ren in dd.
 pose proof(mv _ formation)as formed;rewrite StoredRows.stored_ren,Family.price_ren in formed.
 pose(ev:=action f z).
 eapply (seal14 J (W (rn f Q)) T O (rn f c) ev (rn f grade) (rn f out));[exact large|exact pl| | | |].
 - eapply ArithmeticModelCarrier.original_fact;[apply source_le|exact sm|exact large|exact root].
 - eapply projected14;[exact sm|exact pp|exact mid|exact ps|exact large|exact pl|exact dd].
 - eapply StoredRows.retrieve;[exact formed|exact large|exact pl|apply family_le].
 - eapply transitive;[apply final_cost|exact bill].
Qed.

Lemma with_formation14 G Q R P c z g out
 (m:derives G(model Q R(Succ Q)))(pt:derives G(Projected.model Q R P))
 (src:derives G(tree Q R c (parent14 z)))(data:derives G(inputs14 Q R P z g))
 (cost:derives G(Le(it 795 Q)out)):derives G(completed out c (parent14 z)).
Proof.
 pose proof(and_left _ _ _ (and_left _ _ _ data))as site.
 pose proof(and_right _ _ _ data)as rows. unfold labels14 in rows;cbn [ArithmeticClauseInvariant.formulas map]in rows.
 eapply (Application.source_rule G Q R P (z 0)(z 1)(z 6)(z 8)(z 10)(z 2)(z 4)(z 5)(U g) _ m pt site);
 [pull rows|pull rows|].
 intros J f grade gv mf _ saved _. rewrite completed_ren.
 moved mf m m1. moved mf src src1. moved mf cost pay1. pose proof(mf _ pt)as p1;rewrite Complete.projected_ren in p1.
 pose proof(mf _ data)as data1;rewrite inputs14_ren in data1.
 exact (paid14 _ _ _ _ _ (action f z) _ grade _ m1 p1 src1 data1 saved pay1).
Qed.
Print Assumptions projected14.
Print Assumptions with_formation14.
