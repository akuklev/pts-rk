From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteModel.
From ModelData Require Table Lookup Diagram.
Import FirstOrder FunctionalSyntax.

(** Separate arguments and the original two literal rows at one model. *)
Lemma signed_rows {n} (G : list (formula n)) k (a b : FiniteModel.element k) :
  let i := numeral (FiniteModel.val k a) in
  let j := numeral (FiniteModel.val k b) in
  let c := numeral (Table.period k) in
  let m := Lookup.row c (numeral (Table.membership k)) i j in
  let h := Lookup.row c (numeral (Table.hierarchy k)) i j in
  ((FiniteModel.inc k a b -> derives G m) /\
   (~ FiniteModel.inc k a b -> derives G (neg m))) /\
  ((b = FiniteModel.level k a -> derives G h) /\
   (b <> FiniteModel.level k a -> derives G (neg h))).
Proof. exact (Diagram.model_cells G k a b). Qed.

Print Assumptions signed_rows.
