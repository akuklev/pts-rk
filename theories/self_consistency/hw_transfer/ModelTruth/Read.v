(** Signed ground lookup at raw Hw codes, in the actual R deduction system. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require HSetoidSemantics.
From AppendixA Require FiniteModel.
From Fragments Require CodedFragments.
From Robinson Require ModelDiagram.
From ModelData Require Lookup.
From ModelTruth Require Assignment Table.
Import FirstOrder FunctionalSyntax.

Definition lookup {n} k (p e:term n) := Lookup.row (numeral (Table.period k)) (numeral (Table.truths k)) p e.
Definition index {n} k (i p:term n) := Lookup.row (numeral (Table.period k)) (numeral (Table.axioms k)) i p.

Lemma truth {n} G k p e (P:Table.id p <= Table.window k) (E:e<=Table.window k) :
 @ModelDiagram.reports n G (lookup k (numeral (Table.id p)) (numeral e)) (Table.den k e p).
Proof.
 pose proof (Table.ceiling (Table.window k)) as cap.
 pose proof (@Lookup.ground n G (Table.window k) (Table.truth k) (Table.id p) e ltac:(lia) ltac:(lia)) as cell.
 pose proof (Table.actual k p e) as correct.
 destruct (Table.truth k (Table.id p) e); split; intros; try solve [exact cell]; intuition discriminate.
Qed.

Lemma index_report {n} G k i p (I:i<=Table.window k) (P:Table.id p<=Table.window k) :
 @ModelDiagram.reports n G (index k (numeral i) (numeral (Table.id p))) (CodedFragments.axiom_at i = Some p).
Proof.
 pose proof (Table.ceiling (Table.window k)) as cap.
 pose proof (@Lookup.ground n G (Table.window k) Table.accepted i (Table.id p) ltac:(lia) ltac:(lia)) as cell.
 pose proof (Table.axiom_id i p) as correct.
 destruct (Table.accepted i (Table.id p)); split; intros; try solve [exact cell]; intuition discriminate.
Qed.

Theorem prefix {n} G k i p (I:i<=k) (ax:CodedFragments.axiom_at i = Some p) rho :
 let ec := Assignment.pack k (Assignment.slots p) rho in
 @derives n G (conjunction (index k (numeral i) (numeral (Table.id p)))
                            (lookup k (numeral (Table.id p)) (numeral ec))).
Proof.
 cbv zeta. pose proof (Table.available k i I) as fit; unfold Table.required in fit; rewrite ax in fit.
 pose proof (Table.here k (Assignment.slots p) p) as root. pose proof (Assignment.fits k (Assignment.slots p) rho) as small.
 apply conjunction_intro.
 - apply (proj1 (index_report G k i p ltac:(unfold Table.window;lia) ltac:(lia))), ax.
 - apply (proj1 (truth G k p (Assignment.pack k (Assignment.slots p) rho) ltac:(lia) ltac:(lia))), Assignment.represented.
   exact (CodedFragments.prefix_valid k i p I ax rho).
Qed.
Print Assumptions truth.
Print Assumptions index_report.
Print Assumptions prefix.
